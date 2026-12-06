---------------------------- MODULE OS2Phases ----------------------------
(***************************************************************************)
(* 02-heap.md OS2: the phases of an agent's old-space cycle, each a step   *)
(* of a state machine in the agent's cx (HV3), with the marking helpers    *)
(* of OS3 and the final pause's bounded retries (OS13). Checked by TLC in  *)
(* T2 (L2-26; L-183, L-247). Safety: helpers mark only while marking is    *)
(* on; cx.barrier_state's marking bit is set exactly from the start pause  *)
(* to the end of the final pause; the evacuating bit only in evacuation;   *)
(* the final pause finishes with an empty worklist. Liveness: every cycle  *)
(* that starts ends (the final pause finishes synchronously after         *)
(* MaxRetries retries, OS2 step 3).                                         *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Helpers,      \* the marking helper tasks (OS3)
          MaxRetries,   \* the final pause's retries before it finishes synchronously (4, a target)
          MaxWork       \* the work the start pause can push

VARIABLES phase,        \* "idle", "mark", "final", "evacuate", "sweep"
          marking,      \* cx.barrier_state's marking bit (CT6.5)
          evacuating,   \* cx.barrier_state's evacuating bit
          work,         \* cells on the worklist
          retries,      \* final-pause retries in this cycle
          busy          \* the helpers inside a marking packet

vars == <<phase, marking, evacuating, work, retries, busy>>

Init == /\ phase = "idle" /\ marking = FALSE /\ evacuating = FALSE
        /\ work = 0 /\ retries = 0 /\ busy = {}

\* Step 1, the start pause: roots scanned and pushed, marking switched on.
StartPause == /\ phase = "idle"
              /\ \E w \in 1..MaxWork : work' = w
              /\ phase' = "mark" /\ marking' = TRUE /\ retries' = 0
              /\ UNCHANGED <<evacuating, busy>>

\* Step 2, concurrent marking: a helper takes a packet, traces, may push more.
HelperBegin(h) == /\ phase = "mark" /\ marking /\ work > 0 /\ h \notin busy
                  /\ busy' = busy \cup {h} /\ work' = work - 1
                  /\ UNCHANGED <<phase, marking, evacuating, retries>>
HelperEnd(h) == /\ h \in busy
                /\ \E pushed \in 0..1 : work' = IF work + pushed <= MaxWork THEN work + pushed ELSE work
                /\ busy' = busy \ {h}
                /\ UNCHANGED <<phase, marking, evacuating, retries>>

\* Step 3, the final pause: waits for helpers to finish their packets; finishes or returns to marking.
FinalPause == /\ phase = "mark" /\ busy = {}
              /\ IF work = 0 \/ retries >= MaxRetries
                    THEN /\ phase' = "evacuate" /\ marking' = FALSE /\ evacuating' = TRUE /\ work' = 0
                         /\ UNCHANGED retries
                    ELSE /\ work' = work - 1 /\ retries' = retries + 1
                         /\ UNCHANGED <<phase, marking, evacuating>>
              /\ UNCHANGED busy

\* Step 4, evacuation slices, then step 5, sweeping, then idle.
EndEvacuation == /\ phase = "evacuate" /\ phase' = "sweep" /\ evacuating' = FALSE
                 /\ UNCHANGED <<marking, work, retries, busy>>
EndSweep == /\ phase = "sweep" /\ phase' = "idle"
            /\ UNCHANGED <<marking, evacuating, work, retries, busy>>

Next == \/ StartPause \/ FinalPause \/ EndEvacuation \/ EndSweep
        \/ \E h \in Helpers : HelperBegin(h) \/ HelperEnd(h)

Spec == Init /\ [][Next]_vars /\ WF_vars(FinalPause) /\ WF_vars(EndEvacuation) /\ WF_vars(EndSweep)
        /\ \A h \in Helpers : WF_vars(HelperEnd(h))

TypeOK == /\ phase \in {"idle", "mark", "evacuate", "sweep"}
          /\ work \in 0..MaxWork /\ retries \in 0..MaxRetries /\ busy \subseteq Helpers

MarkingExactlyInMark == marking <=> (phase = "mark")
HelpersOnlyWhileMarking == busy # {} => marking
EvacuatingOnlyInEvacuation == evacuating <=> (phase = "evacuate")
FinishedWithEmptyWorklist == phase \in {"evacuate", "sweep"} => work = 0
CycleEnds == (phase = "mark") ~> (phase = "idle")
=============================================================================
