--------------------------- MODULE WK7PublicWeak ----------------------------
(***************************************************************************)
(* 02-heap.md WK7: cross-collector WeakMap ephemeron handshake between the *)
(* cluster public collector and per-agent local weak lists.                *)
(* Checked by TLC in T2 (HV3, VT18).                                       *)
(* Models a private WeakMap containing an entry (k_pub -> v_priv) where    *)
(* v_priv holds a reference back to k_pub (or a second public cell k2).    *)
(* Invariants:                                                             *)
(*  - If WeakMap and k_pub are live when entering weak_clear, v_priv is    *)
(*    marked live (and transitive public target k2 is marked public live). *)
(*  - If k_pub is NOT rooted outside the WeakMap/v_priv cycle, neither     *)
(*    k_pub nor v_priv becomes falsely marked, and FinalWeakClear clears   *)
(*    the entry cleanly before sweep.                                      *)
(***************************************************************************)
EXTENDS Naturals

VARIABLES KeyRooted, MapLive

VARIABLES phase,        \* "idle", "mark", "weak_wait", "weak_clear", "sweep"
          k_live,       \* public mark bit on k_pub
          k2_live,      \* public mark bit on k2 (reachable from v_priv)
          v_live,       \* private mark bit on v_priv
          progress,     \* TRUE when current WK7 round marked a new v_live or k2_live
          cleared       \* TRUE when FinalWeakClear cleared dead (k_pub -> v_priv) entry

vars == <<KeyRooted, MapLive, phase, k_live, k2_live, v_live, progress, cleared>>

Init == /\ KeyRooted \in BOOLEAN
        /\ MapLive \in BOOLEAN
        /\ phase = "idle"
        /\ k_live = FALSE
        /\ k2_live = FALSE
        /\ v_live = FALSE
        /\ progress = FALSE
        /\ cleared = FALSE

\* PC1 + PC3 + local initial mark: strong roots mark k_pub if KeyRooted.
StartAndMark ==
    /\ UNCHANGED <<KeyRooted, MapLive>>
    /\ phase = "idle"
    /\ phase' = "weak_wait"
    /\ k_live' = KeyRooted
    /\ k2_live' = FALSE
    /\ v_live' = FALSE
    /\ progress' = FALSE
    /\ cleared' = FALSE

\* WK7 wait round: agent wakes pending ephemeron if MapLive and k_live; marking v_priv also marks k2_live.
WakeRound ==
    /\ UNCHANGED <<KeyRooted, MapLive>>
    /\ phase = "weak_wait"
    /\ IF MapLive /\ k_live /\ ~v_live
          THEN /\ v_live' = TRUE
               /\ k2_live' = TRUE
               /\ progress' = TRUE
          ELSE /\ UNCHANGED <<v_live, k2_live>>
               /\ progress' = FALSE
    /\ UNCHANGED <<phase, k_live, cleared>>

\* Coordinator checks WK7 convergence: repeat if progress occurred, else enter final weak clear.
AdvanceToClear ==
    /\ UNCHANGED <<KeyRooted, MapLive>>
    /\ phase = "weak_wait"
    /\ ~(MapLive /\ k_live /\ ~v_live)
    /\ ~progress
    /\ phase' = "weak_clear"
    /\ UNCHANGED <<k_live, k2_live, v_live, progress, cleared>>

\* WK7 final clearing: clear WeakMap entry iff key k_pub remained unmarked.
FinalClear ==
    /\ UNCHANGED <<KeyRooted, MapLive>>
    /\ phase = "weak_clear"
    /\ cleared' = (MapLive /\ ~k_live)
    /\ phase' = "sweep"
    /\ UNCHANGED <<k_live, k2_live, v_live, progress>>

FinishSweep ==
    /\ UNCHANGED <<KeyRooted, MapLive>>
    /\ phase = "sweep"
    /\ phase' = "idle"
    /\ UNCHANGED <<k_live, k2_live, v_live, progress, cleared>>

Next == StartAndMark \/ WakeRound \/ AdvanceToClear \/ FinalClear \/ FinishSweep

Spec ==
    Init /\ [][Next]_vars
    /\ WF_vars(WakeRound)
    /\ WF_vars(AdvanceToClear)
    /\ WF_vars(FinalClear)
    /\ WF_vars(FinishSweep)

TypeOK ==
    /\ phase \in {"idle", "weak_wait", "weak_clear", "sweep"}
    /\ k_live \in BOOLEAN /\ k2_live \in BOOLEAN /\ v_live \in BOOLEAN
    /\ progress \in BOOLEAN /\ cleared \in BOOLEAN

ClearedOnlyAtWeakClearOrLater ==
    cleared => phase \in {"weak_clear", "sweep", "idle"}

LivePublicKeyPreservesValue ==
    (phase \in {"weak_clear", "sweep"} /\ MapLive /\ KeyRooted) => (k_live /\ v_live /\ k2_live /\ ~cleared)

DeadPublicKeyCycleCleared ==
    (phase = "sweep" /\ MapLive /\ ~KeyRooted) => (~k_live /\ ~v_live /\ ~k2_live /\ cleared)

DeadMapCannotRetainValue ==
    (phase = "sweep" /\ ~MapLive) => (~v_live /\ ~k2_live /\ ~cleared)

Wk7Completes == (phase = "weak_wait") ~> (phase = "idle")
=============================================================================
