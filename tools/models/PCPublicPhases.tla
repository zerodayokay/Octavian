--------------------------- MODULE PCPublicPhases ---------------------------
(***************************************************************************)
(* Model the public cycle in halo/public_protocol.mk, including flag copy *)
(* (and Dekker Join/StartCycle ordering), PC3 cluster marking helpers,     *)
(* PC4 SATB flush handshake rounds, and PC5 join/leave participation.      *)
(* Agent join and leave are atomic here. Scheduler tests check the stores. *)
(* Safety: flag_word active exactly from PC1 through WK7 wait; helpers     *)
(* mark only while cycle active; PC6 sweep runs only after all active      *)
(* agents reported, the worklist is empty, and an empty SATB drain round   *)
(* acknowledged by every active agent; any agent joining while flag_word   *)
(* is active copies the marking bit.                                       *)
(* Liveness: every public cycle that starts returns to idle (bounded SATB  *)
(* disturbances / finite work).                                            *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Agents,       \* set of agent slots (e.g., {a1, a2})
          Helpers,      \* cluster marking helper tasks (PC3)
          MaxWork,      \* maximum work items on PublicWorklist
          MaxSatbEvents \* bound on new SATB pushes to guarantee finite PC4 rounds

VARIABLES phase,        \* "idle", "mark", "drain", "weak_wait", "weak_clear", "sweep"
          flag_on,      \* PC1 PublicProtocol.flag_word bit 0
          active,       \* active agent slots (PC5)
          copied,       \* agents whose local barrier_state has BarrierStatePublicMark
          reported,     \* agents that reported their PC1 local roots
          acked,        \* agents that acked the current PC4 drain round
          work,         \* items on PublicWorklist
          unseen,       \* unmarked cells that tracing can still discover
          satb_budget,  \* remaining concurrent SATB mutations possible before quiescent
          busy          \* marking helpers currently tracing a packet

vars == <<phase, flag_on, active, copied, reported, acked, work, satb_budget, busy, unseen>>

Init == /\ phase = "idle"
        /\ flag_on = FALSE
        /\ active \in SUBSET Agents /\ active # {}
        /\ copied = {}
        /\ reported = {}
        /\ acked = {}
        /\ work = 0
        /\ unseen = 0
        /\ satb_budget = MaxSatbEvents
        /\ busy = {}

\* PC1: coordinator prepares public blocks and sets flag_word active.
StartCycle == /\ phase = "idle"
              /\ \E w \in 1..MaxWork : work' = w
              /\ phase' = "mark"
              /\ flag_on' = TRUE
              /\ reported' = {}
              /\ acked' = {}
              /\ satb_budget' = MaxSatbEvents
              /\ unseen' = MaxWork - work'
              /\ copied' = {}
              /\ UNCHANGED <<active, busy>>

\* PC1: active agent copies flag_word, greys roots, and reports after local marking.
AgentCopyAndReport(a) ==
    /\ a \in active
    /\ phase = "mark"
    /\ a \notin reported
    /\ copied' = copied \cup {a}
    /\ reported' = reported \cup {a}
    /\ UNCHANGED <<phase, flag_on, active, acked, work, satb_budget, busy, unseen>>

\* PC3: cluster marking helper traces a public worklist item.
HelperBegin(h) ==
    /\ phase \in {"mark", "weak_wait"}
    /\ flag_on
    /\ work > 0
    /\ h \notin busy
    /\ busy' = busy \cup {h}
    /\ work' = work - 1
    /\ UNCHANGED <<phase, flag_on, active, copied, reported, acked, satb_budget, unseen>>

HelperEnd(h) ==
    /\ h \in busy
    /\ \E pushed \in 0..unseen :
          /\ work + pushed <= MaxWork
          /\ work' = work + pushed
          /\ unseen' = unseen - pushed
    /\ busy' = busy \ {h}
    /\ UNCHANGED <<phase, flag_on, active, copied, reported, acked, satb_budget>>

\* PC5: agent spawns/joins mid-cycle (Dekker: active then reads flag_word; counts as reported/acked).
AgentJoin(a) ==
    /\ a \in Agents \ active
    /\ active' = active \cup {a}
    \* SlotJoinAt advances the report and drain stamps even in sweep.
    /\ IF flag_on \/ phase = "sweep"
          THEN /\ copied' = IF flag_on THEN copied \cup {a} ELSE copied
               /\ reported' = reported \cup {a}
               /\ acked' = acked \cup {a}
          ELSE /\ UNCHANGED <<copied, reported, acked>>
    /\ UNCHANGED <<phase, flag_on, work, satb_budget, busy, unseen>>

\* PC5: agent exits/tears down (04 17 step 1b: leave drops slot from participation).
AgentLeave(a) ==
    /\ a \in active
    /\ Cardinality(active) > 1
    /\ active' = active \ {a}
    /\ copied' = copied \ {a}
    /\ reported' = reported \ {a}
    /\ acked' = acked \ {a}
    /\ UNCHANGED <<phase, flag_on, work, satb_budget, busy, unseen>>

\* PC4: once all active agents reported and initial worklist is drained, start SATB flush round.
EnterDrainRound ==
    /\ phase = "mark"
    /\ busy = {}
    /\ work = 0
    /\ active \subseteq reported
    /\ phase' = "drain"
    /\ acked' = {}
    /\ UNCHANGED <<flag_on, active, copied, reported, work, satb_budget, busy, unseen>>

\* PC4: active agent drains SATB buffer (optionally pushing public refs onto PublicWorklist) and acks round.
AgentAckDrain(a) ==
    /\ phase = "drain"
    /\ a \in active
    /\ a \notin acked
    /\ acked' = acked \cup {a}
    /\ IF satb_budget > 0
          THEN \E push \in 0..1 :
               /\ work + push <= MaxWork
               /\ work' = work + push
               /\ satb_budget' = satb_budget - push
          ELSE UNCHANGED <<work, satb_budget>>
    /\ UNCHANGED <<phase, flag_on, active, copied, reported, busy, unseen>>

\* PC4 decision: if SATB drain pushed work, return to marking; else advance to WK7 wait.
FinishDrainRound ==
    /\ phase = "drain"
    /\ active \subseteq acked
    /\ IF work > 0
          THEN phase' = "mark"
          ELSE phase' = "weak_wait"
    /\ UNCHANGED <<flag_on, active, copied, reported, acked, work, satb_budget, busy, unseen>>

\* WK7 wait -> WK7 clear (`flag_word` remains raised until PC6 sweep).
EnterWeakClear ==
    /\ phase = "weak_wait"
    /\ work = 0
    /\ busy = {}
    /\ phase' = "weak_clear"
    /\ UNCHANGED <<flag_on, active, copied, reported, acked, work, satb_budget, busy, unseen>>

\* PC6 sweep -> idle (drops active marking `flag_word`).
EnterSweep ==
    /\ phase = "weak_clear"
    /\ phase' = "sweep"
    /\ flag_on' = FALSE
    /\ copied' = {}
    /\ UNCHANGED <<active, reported, acked, work, satb_budget, busy, unseen>>

FinishSweep ==
    /\ phase = "sweep"
    /\ phase' = "idle"
    /\ UNCHANGED <<flag_on, active, copied, reported, acked, work, satb_budget, busy, unseen>>

Next ==
    \/ StartCycle
    \/ EnterDrainRound
    \/ FinishDrainRound
    \/ EnterWeakClear
    \/ EnterSweep
    \/ FinishSweep
    \/ \E a \in Agents : AgentCopyAndReport(a) \/ AgentJoin(a) \/ AgentLeave(a) \/ AgentAckDrain(a)
    \/ \E h \in Helpers : HelperBegin(h) \/ HelperEnd(h)

Spec ==
    Init /\ [][Next]_vars
    /\ WF_vars(EnterDrainRound)
    /\ WF_vars(FinishDrainRound)
    /\ WF_vars(EnterWeakClear)
    /\ WF_vars(EnterSweep)
    /\ WF_vars(FinishSweep)
    /\ \A a \in Agents : WF_vars(AgentCopyAndReport(a)) /\ WF_vars(AgentAckDrain(a))
    /\ \A h \in Helpers : WF_vars(HelperBegin(h)) /\ WF_vars(HelperEnd(h))

TypeOK ==
    /\ phase \in {"idle", "mark", "drain", "weak_wait", "weak_clear", "sweep"}
    /\ flag_on \in BOOLEAN
    /\ active \subseteq Agents /\ active # {}
    /\ copied \subseteq Agents
    /\ reported \subseteq Agents
    /\ acked \subseteq Agents
    /\ work \in 0..MaxWork
    /\ unseen \in 0..MaxWork
    /\ satb_budget \in 0..MaxSatbEvents
    /\ busy \subseteq Helpers

FlagWordMatchesMarking == flag_on <=> (phase \in {"mark", "drain", "weak_wait", "weak_clear"})
ReportsRequireBarrier == flag_on => (reported \subseteq copied /\ copied \subseteq active)
HelpersOnlyWhilePublicMarking == busy # {} => flag_on
SweepOnlyAfterReportAndEmptyDrain ==
    phase = "sweep" => (work = 0 /\ busy = {} /\ active \subseteq reported /\ active \subseteq acked)
PublicCycleEnds == (phase = "mark") ~> (phase = "idle")
=============================================================================
