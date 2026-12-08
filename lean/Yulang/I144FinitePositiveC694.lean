import Yulang.I144PositiveSearchTotalC694

namespace Yulang.I144.C694
open C693.GroundSchema (schema)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)

namespace Search

def Proper (m : Search α) : Prop := m.Stable ∧ m.Settles

theorem lift_proper (a : Option α) : (Search.lift a).Proper :=
  ⟨lift_stable a,lift_settles a⟩

theorem pure_proper (a : α) : (pure a : Search α).Proper :=
  ⟨by intro β k hk; exact hk a,pure_settles a⟩

theorem bind_proper (m : Search α) (f : α → Search β) (hm : m.Proper)
    (hf : ∀ a, (f a).Proper) : (Search.bind m f).Proper :=
  ⟨bind_stable _ _ hm.1 (fun a => (hf a).1),
   bind_settles _ _ hm.2 (fun a => (hf a).1) (fun a => (hf a).2)⟩

theorem choose_proper (a : List α) : (choose a).Proper :=
  ⟨choose_stable a,choose_settles a⟩

theorem assignments_proper (a : List α) (n : Nat) : (assignments a n).Proper :=
  ⟨assignments_stable a n,assignments_settle a n⟩

end Search

open Search (lift_proper pure_proper bind_proper choose_proper assignments_proper)

theorem request_search_finite {a : Resolved s} {ds : Declarations Empty} {env : List Output}
    (cut op : Nat) (x : SourceCert (schema ds) env a)
    (slot : Option (Declaration Empty)) (hit : ds[op]? = slot) :
    (requestSearch cut op x slot hit).Proper := by
  cases slot with
  | none => rw [requestSearch]; apply lift_proper
  | some r =>
    rw [requestSearch]
    apply bind_proper _ _ (lift_proper _)
    intro arg
    split
    · apply bind_proper _ _ (assignments_proper _ _)
      intro assignment
      exact lift_proper _
    · exact lift_proper _

theorem verify_search_finite (ds : Declarations Empty) (cut : Nat) (pool : List Closed)
    (env : List Output) (t : Resolved s) : (verifySearch ds cut pool env t).Proper := by
  induction t generalizing env with
  | var j => exact lift_proper _
  | lit b => rw [verifySearch]; apply pure_proper
  | emptyRecord => rw [verifySearch]; apply pure_proper
  | lam b ih =>
    rw [verifySearch]
    apply bind_proper _ _ (choose_proper _)
    intro c
    apply bind_proper _ _ (ih _)
    intro typed
    apply pure_proper
  | app a b xa xb
  | pair a b xa xb
  | record l a b xa xb =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | letE a b xa xb =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    apply pure_proper
  | branch g a b xg xa xb =>
    rw [verifySearch]
    apply bind_proper _ _ (xg _)
    intro tg
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | variant l a xa =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro ta
    exact lift_proper _
  | request op a xa =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro tx
    apply request_search_finite
  | handler p op a b c xa xb xc =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    split
    · exact lift_proper _
    · split
      · apply bind_proper _ _ (lift_proper _)
        intro rep
        apply bind_proper _ _ (xc _)
        intro first
        exact lift_proper _
      · exact lift_proper _
  | fst a xa | snd a xa | field _ a xa =>
    rw [verifySearch]
    apply bind_proper _ _ (xa _)
    intro typed
    exact lift_proper _
  | boundary _ _ _ => exact lift_proper _

theorem builtin_search_finite (cut : Nat) (i : Input s) : (builtinSearch cut i).Proper := by
  unfold builtinSearch
  apply bind_proper _ _ (verify_search_finite _ _ _ _ _)
  intro value
  cases value
  apply pure_proper

theorem search_stabilizes_at_finite_credit (cut : Nat) (i : Input s) :
    ∃ c, Search.ready (probeSearch cut c i) ∧
      ∀ d, probeSearch cut (c+d) i = Search.shift d (probeSearch cut c i) :=
  Search.final_tail _ (builtin_search_finite cut i).1 (builtin_search_finite cut i).2

theorem success_from_any_smaller_credit (cut big small : Nat) (i : Input s)
    (le : small ≤ big) (abandoned : (probeSearch cut big i).2 = none) :
    (probeSearch cut small i).2 = none := by
  cases h : (probeSearch cut small i).2 with
  | none => rfl
  | some a =>
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,success_does_not_depend_on_extra_credit cut small d i a h] at abandoned
    contradiction

theorem searched_failure_persists_for_all_credit (cut credit blind : Nat) (i : Input s)
    (noneFound : (probeSearch cut credit i).2 = none)
    (finished : 0 < (probeSearch cut credit i).1) :
    (probeSearch cut blind i).2 = none := by
  by_cases le : blind ≤ credit
  · exact success_from_any_smaller_credit cut credit blind i le noneFound
  · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge le))
    rw [e,explored_failure_stable cut credit d i noneFound finished]

end Yulang.I144.C694
