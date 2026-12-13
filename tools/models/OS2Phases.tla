---------------------------- MODULE OS2Phases ----------------------------
(***************************************************************************)
(* Model the private marking handshake in halo/cycle.mk and phases.mk.     *)
(* The helper's announcement and check are one action here. The scheduler *)
(* tests in verify/tests_os2_sim.mk interleave the two atomic operations. *)
(* A cell can be discovered only once during a cycle. External allocation *)
(* and the wait for the public weak-key decision are outside this model.   *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Helpers, MaxRetries, MaxWork
VARIABLES phase, marking, evacuating, work, undiscovered, retries, busy

vars == <<phase, marking, evacuating, work, undiscovered, retries, busy>>

Init == /\ phase = "idle" /\ marking = FALSE /\ evacuating = FALSE
        /\ work = 0 /\ undiscovered = 0 /\ retries = 0 /\ busy = {}

StartPause == /\ phase = "idle"
              /\ \E w \in 1..MaxWork : work' = w
              /\ undiscovered' = MaxWork - work'
              /\ phase' = "mark" /\ marking' = TRUE /\ retries' = 0
              /\ UNCHANGED <<evacuating, busy>>

\* A packet can discover any number of previously unmarked cells.
Trace(queued) == \E pushed \in 0..undiscovered :
                     /\ work' = queued + pushed
                     /\ undiscovered' = undiscovered - pushed

HelperBegin(h) == /\ phase = "mark" /\ marking /\ work > 0 /\ h \notin busy
                  /\ busy' = busy \cup {h} /\ work' = work - 1
                  /\ UNCHANGED <<phase, marking, evacuating, retries, undiscovered>>
HelperEnd(h) == /\ h \in busy
                /\ Trace(work) /\ busy' = busy \ {h}
                /\ UNCHANGED <<phase, marking, evacuating, retries>>

\* MarkStep drains work on the agent too, including when helpers are off.
Assist == /\ phase = "mark" /\ work > 0 /\ Trace(work - 1)
          /\ UNCHANGED <<phase, marking, evacuating, busy, retries>>

\* FinishMarking publishes PhaseFinal before reading Busy. Helpers already
\* holding a packet may still push work, but no new packet can start.
BeginFinal == /\ phase = "mark" /\ work = 0 /\ phase' = "final"
              /\ UNCHANGED <<marking, evacuating, work, undiscovered, retries, busy>>

Retry == /\ phase = "final" /\ busy # {} /\ retries < MaxRetries
         /\ phase' = "mark" /\ retries' = retries + 1
         /\ UNCHANGED <<marking, evacuating, work, undiscovered, busy>>

\* Once the retry budget is spent the agent waits in "final". It drains
\* all remaining work synchronously after the last helper leaves.
FinishFinal == /\ phase = "final" /\ busy = {}
               /\ phase' = "evacuate" /\ marking' = FALSE /\ evacuating' = TRUE
               /\ work' = 0 /\ UNCHANGED <<undiscovered, retries, busy>>

EndEvacuation == /\ phase = "evacuate" /\ phase' = "sweep" /\ evacuating' = FALSE
                 /\ UNCHANGED <<marking, work, undiscovered, retries, busy>>
EndSweep == /\ phase = "sweep" /\ phase' = "idle"
            /\ UNCHANGED <<marking, evacuating, work, undiscovered, retries, busy>>

AgentStep == Assist \/ BeginFinal \/ Retry \/ FinishFinal \/ EndEvacuation \/ EndSweep
Next == \/ StartPause \/ AgentStep
        \/ \E h \in Helpers : HelperBegin(h) \/ HelperEnd(h)

Spec == Init /\ [][Next]_vars /\ WF_vars(AgentStep)
        /\ \A h \in Helpers : WF_vars(HelperEnd(h))

TypeOK == /\ phase \in {"idle", "mark", "final", "evacuate", "sweep"}
          /\ work \in 0..MaxWork /\ undiscovered \in 0..MaxWork
          /\ work + undiscovered <= MaxWork
          /\ retries \in 0..MaxRetries /\ busy \subseteq Helpers

MarkingExactlyInMark == marking <=> (phase \in {"mark", "final"})
HelpersOnlyWhileMarking == busy # {} => marking
EvacuatingOnlyInEvacuation == evacuating <=> (phase = "evacuate")
FinishedWithEmptyWorklist == phase \in {"evacuate", "sweep", "idle"} => work = 0
CycleEnds == (phase = "mark") ~> (phase = "idle")
=============================================================================
