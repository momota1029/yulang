import Yulang.I144PositiveCreditStabilityC694

namespace Yulang.I144.C694
open Search (lift_stable bind_stable choose_stable)
open C693.GroundSchema (schema)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)

private theorem pure_stable (a : α) : (pure a : Search α).Stable := by
  intro β k hk
  exact hk a

theorem request_search_stable {a : Resolved s} {ds : Declarations Empty} {env : List Output}
    (cut op : Nat) (x : SourceCert (schema ds) env a)
    (slot : Option (Declaration Empty)) (hit : ds[op]? = slot) :
    (requestSearch cut op x slot hit).Stable := by
  cases slot with
  | none => rw [requestSearch]; apply lift_stable
  | some r =>
    rw [requestSearch]
    apply bind_stable _ _ (lift_stable _)
    intro arg
    split
    · apply bind_stable _ _ (Search.assignments_stable _ _)
      intro assignment
      exact lift_stable _
    · exact lift_stable _

theorem verify_search_stable (ds : Declarations Empty) (cut : Nat) (pool : List Closed)
    (env : List Output) (t : Resolved s) : (verifySearch ds cut pool env t).Stable := by
  induction t generalizing env with
  | var j => exact lift_stable _
  | lit b => rw [verifySearch]; apply pure_stable
  | emptyRecord => rw [verifySearch]; apply pure_stable
  | lam b ih =>
    rw [verifySearch]
    apply bind_stable _ _ (choose_stable _)
    intro c
    apply bind_stable _ _ (ih _)
    intro typed
    apply pure_stable
  | app a b xa xb
  | pair a b xa xb
  | record l a b xa xb =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro tx
    apply bind_stable _ _ (xb _)
    intro ty
    exact lift_stable _
  | letE a b xa xb =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro tx
    apply bind_stable _ _ (xb _)
    intro ty
    apply pure_stable
  | branch g a b xg xa xb =>
    rw [verifySearch]
    apply bind_stable _ _ (xg _)
    intro tg
    apply bind_stable _ _ (xa _)
    intro tx
    apply bind_stable _ _ (xb _)
    intro ty
    exact lift_stable _
  | variant l a xa =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro ta
    exact lift_stable _
  | request op a xa =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro tx
    apply request_search_stable
  | handler p op a b c xa xb xc =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro tx
    apply bind_stable _ _ (xb _)
    intro ty
    split
    · exact lift_stable _
    · split
      · apply bind_stable _ _ (lift_stable _)
        intro rep
        apply bind_stable _ _ (xc _)
        intro first
        exact lift_stable _
      · exact lift_stable _
  | fst a xa | snd a xa | field _ a xa =>
    rw [verifySearch]
    apply bind_stable _ _ (xa _)
    intro typed
    exact lift_stable _
  | boundary _ _ _ => exact lift_stable _

theorem builtin_search_stable (cut : Nat) (i : Input s) : (builtinSearch cut i).Stable := by
  unfold builtinSearch
  apply bind_stable _ _ (verify_search_stable _ _ _ _ _)
  intro value
  cases value
  apply pure_stable

theorem success_does_not_depend_on_extra_credit (cut credit extra : Nat) (i : Input s)
    (a : Positive i) (h : (probeSearch cut credit i).2 = some a) :
    probeSearch cut (credit+extra) i = ((probeSearch cut credit i).1+extra,some a) :=
  Search.first_success_persists _ (builtin_search_stable cut i) credit extra a h

theorem explored_failure_stable (cut credit extra : Nat) (i : Input s)
    (h : (probeSearch cut credit i).2 = none) (rem : 0 < (probeSearch cut credit i).1) :
    probeSearch cut (credit+extra) i = ((probeSearch cut credit i).1+extra,none) := by
  have t := Search.first_stable _ (builtin_search_stable cut i) credit extra (Or.inl rem)
  change ((builtinSearch cut i).first credit).2 = none at h
  simpa only [probeSearch,Search.shift,h] using t

end Yulang.I144.C694
