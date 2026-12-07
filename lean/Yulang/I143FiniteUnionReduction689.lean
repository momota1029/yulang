import Yulang.I143PureBranchAdapter689

/-! A safe, local reduction suggested by the legacy union failure:
closed primitive unions can be compared by inclusion. Unknown type
terms are not rewritten, and a right union must not in general be
replaced by a disjunction of comparisons with its two branches. -/
namespace Yulang.I143.C689.FiniteUnionReduction
open Yulang.I143.C687
open Yulang.Inference (Base)
open Core.PresenceGeneration (TyTerm Comp)
open Common (Subtype)

def read : TyTerm α → Option (List Base)
  | .bottom => some []
  | .base a => some [a]
  | .union l r => do
    let a ← read l
    let b ← read r
    some (a ++ b)
  | _ => none

private theorem glue (xs ys : List Base) :
    Common.Equivalent (BaseUnionOrder.ty (xs++ys))
      (.union (BaseUnionOrder.ty xs) (BaseUnionOrder.ty ys)) := by
  constructor
  · apply (BaseUnionOrder.source_union _ _).mpr
    intro t mem
    have side := ((Common.common_union_is_join (BaseUnionOrder.ty xs) (BaseUnionOrder.ty ys) _).mp
      (Common.subtype_refl _))
    exact (List.mem_append.mp mem).elim
      (fun h => Common.subtype_trans ((BaseUnionOrder.contains_base _ _).mpr h) side.1)
      (fun h => Common.subtype_trans ((BaseUnionOrder.contains_base _ _).mpr h) side.2)
  · apply (Common.common_union_is_join _ _ _).mpr
    exact ⟨(BaseUnionOrder.subset_iff _ _).mpr (fun _ h => List.mem_append_left _ h),
      (BaseUnionOrder.subset_iff _ _).mpr (fun _ h => List.mem_append_right _ h)⟩

private theorem equivalent_base (x : Base) :
    Common.Equivalent (.base x) (BaseUnionOrder.ty [x]) := by
  exact ⟨(BaseUnionOrder.contains_base _ _).mpr List.mem_cons_self,
    (BaseUnionOrder.source_union _ _).mpr (fun a h => by
      have who := List.mem_singleton.mp h
      subst a
      exact Common.subtype_refl _)⟩

theorem reading_sound (t : TyTerm α) (xs : List Base) (h : read t = some xs)
    (env : α → Comp Common.model) :
    Common.Equivalent (t.eval Common.model env) (BaseUnionOrder.ty xs) := by
  fun_induction read t generalizing xs
  case case1 =>
    have eq : [] = xs := Option.some.inj h
    subst xs
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  case case2 b =>
    have eq : [b] = xs := Option.some.inj h
    subst xs
    exact equivalent_base b
  case case3 l r ihL ihR =>
    cases x : read l with
    | none => simp [x] at h
    | some left =>
      cases y : read r with
      | none => simp [x,y] at h
      | some right =>
        simp [x,y] at h
        subst xs
        have a := ihL left x
        have b := ihR right y
        have e := glue left right
        exact Common.equivalent_trans
          ⟨Common.common_union_mono a.1 b.1,Common.common_union_mono a.2 b.2⟩ ⟨e.2,e.1⟩
  case case4 => contradiction

def compare (s t : TyTerm α) : Option Bool := do
  let a ← read s
  let b ← read t
  some (a.all fun x => decide (x ∈ b))

theorem exact_comparison (s t : TyTerm α) (answer : Bool) (found : compare s t = some answer)
    (env : α → Comp Common.model) :
    Subtype (s.eval Common.model env) (t.eval Common.model env) ↔ answer = true := by
  cases a : read s with
  | none => simp [compare,a] at found
  | some xs =>
    cases b : read t with
    | none => simp [compare,a,b] at found
    | some ys =>
      have x := reading_sound s xs a env
      have y := reading_sound t ys b env
      have gate : (xs.all fun z => decide (z ∈ ys)) = answer := by
        simpa [compare,a,b] using found
      rw [← gate,List.all_eq_true]
      simp only [decide_eq_true_eq]
      rw [← BaseUnionOrder.subset_iff]
      exact ⟨fun h => Common.subtype_trans x.2 (Common.subtype_trans h y.1),
        fun h => Common.subtype_trans x.1 (Common.subtype_trans h y.2)⟩

theorem not_right_split :
    let joined := BaseUnionOrder.ty [.bool,.int]
    Subtype joined (CommonSyntax.Layer.union (.base .bool) (.base .int)) ∧
      ¬ (Subtype joined (.base .bool) ∨ Subtype joined (.base .int)) := by
  dsimp only
  refine ⟨(BaseUnionOrder.source_union _ _).mpr ?_,?_⟩
  · intro a hit
    have j := (Common.common_union_is_join (.base .bool) (.base .int) _).mp
      (Common.subtype_refl (CommonSyntax.Layer.union (.base .bool) (.base .int)))
    rcases List.mem_cons.mp hit with eq | tail
    · subst a; exact j.1
    · have eq := List.mem_singleton.mp tail
      subst a; exact j.2
  · rintro (f | g)
    · have only := (BaseUnionOrder.source_union _ _).mp f .int (by decide)
      have no := (BaseOrder.base_iff .int .bool).mp only
      contradiction
    · have only := (BaseUnionOrder.source_union _ _).mp g .bool (by decide)
      have no := (BaseOrder.base_iff .bool .int).mp only
      contradiction

end Yulang.I143.C689.FiniteUnionReduction
