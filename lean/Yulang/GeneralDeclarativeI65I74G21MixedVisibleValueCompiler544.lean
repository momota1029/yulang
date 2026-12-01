import Yulang.GeneralDeclarativeI65I74G21NestedVisibleAgreement544
import Yulang.GeneralDeclarativeI65I74G21ValueRowIndependence543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)

abbrev VisibleValuePairs544 := List (TyTerm Nat × TyTerm Nat)
abbrev MixedVisibleData544 := FullUnionViewPairs542 × VisibleValuePairs544

def visibleValueEqRowIndependent544 (pair : TyTerm Nat × TyTerm Nat) : Prop :=
  valueHasNoWrittenRowVariables543 pair.1 = true ∧ valueHasNoWrittenRowVariables543 pair.2 = true

instance (p : TyTerm Nat × TyTerm Nat) : Decidable (visibleValueEqRowIndependent544 p) :=
  inferInstanceAs (Decidable (_ = true ∧ _ = true))

def RetainedVisibleValuesHold544 (m : AuthoredAssignment541) (ps : VisibleValuePairs544) : Prop :=
  ∀ p ∈ ps, sameActualAuthoredValue544 p.1 p.2 m

def MixedVisibleMeaning544 (m : AuthoredAssignment541) (d : MixedVisibleData544) : Prop :=
  FullUnionPairsHold542 m d.1 ∧ RetainedVisibleValuesHold544 m d.2

structure CheckedMixedVisibleEq544 (p : AuthoredAssignment541 → Prop) where
  data : MixedVisibleData544
  exact : ∀ m, p m ↔ MixedVisibleMeaning544 m data
  retained : ∀ a ∈ data.2, visibleValueEqRowIndependent544 a

theorem actual_retained_visible_value_equations_survive_row_replacement_with_identical_values544
    {d : VisibleValuePairs544} (certified : ∀ p ∈ d, visibleValueEqRowIndependent544 p)
    (a b : AuthoredAssignment541) (same : ∀ n, (a n).1 = (b n).1) :
    RetainedVisibleValuesHold544 a d ↔ RetainedVisibleValuesHold544 b d := by
  have eq (p : TyTerm Nat × TyTerm Nat) (h : p ∈ d) :
      sameActualAuthoredValue544 p.1 p.2 a ↔ sameActualAuthoredValue544 p.1 p.2 b := by
    obtain ⟨l,r⟩ := certified p h
    unfold sameActualAuthoredValue544
    rw [a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543 a b same p.1 l,
      a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543 a b same p.2 r]
  exact ⟨fun h p hp => (eq p hp).mp (h p hp),fun h p hp => (eq p hp).mpr (h p hp)⟩

def liftPureVisibleEq544 {p : AuthoredAssignment541 → Prop}
    (x : CheckedVisibleEq544 p) : CheckedMixedVisibleEq544 p where
  data := (x.rows,[])
  exact := fun m => by simp [MixedVisibleMeaning544,RetainedVisibleValuesHold544,x.exact]
  retained := fun _ h => by cases h

def oneRetainedVisibleEq544 (a b : TyTerm Nat)
    (h : visibleValueEqRowIndependent544 (a,b)) :
    CheckedMixedVisibleEq544 (sameActualAuthoredValue544 a b) where
  data := ([],[(a,b)])
  exact := fun m => by
    simp [MixedVisibleMeaning544,FullUnionPairsHold542,RetainedVisibleValuesHold544]
  retained := fun p mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact h

def transportMixedVisibleEq544 {p q : AuthoredAssignment541 → Prop} (pq : ∀ m, p m ↔ q m)
    (x : CheckedMixedVisibleEq544 q) : CheckedMixedVisibleEq544 p :=
  ⟨x.data,fun m => (pq m).trans (x.exact m),x.retained⟩

def appendMixedVisibleData544 (a b : MixedVisibleData544) : MixedVisibleData544 :=
  (a.1++b.1,a.2++b.2)

theorem append_mixed_visible_data_checks_both_original_components544
    (a b : MixedVisibleData544) (m : AuthoredAssignment541) :
    MixedVisibleMeaning544 m (appendMixedVisibleData544 a b) ↔
      MixedVisibleMeaning544 m a ∧ MixedVisibleMeaning544 m b := by
  constructor
  · intro both
    exact ⟨⟨fun p h => both.1 p (List.mem_append_left _ h),fun p h => both.2 p (List.mem_append_left _ h)⟩,
      ⟨fun p h => both.1 p (List.mem_append_right _ h),fun p h => both.2 p (List.mem_append_right _ h)⟩⟩
  · rintro ⟨aok,bok⟩
    exact ⟨fun p h => (List.mem_append.mp h).elim (aok.1 p) (bok.1 p),
      fun p h => (List.mem_append.mp h).elim (aok.2 p) (bok.2 p)⟩

def mixedVisibleConj544 {p q : AuthoredAssignment541 → Prop}
    (a : CheckedMixedVisibleEq544 p) (b : CheckedMixedVisibleEq544 q) :
    CheckedMixedVisibleEq544 (fun m => p m ∧ q m) where
  data := appendMixedVisibleData544 a.data b.data
  exact := fun m => by rw [append_mixed_visible_data_checks_both_original_components544,a.exact m,b.exact m]
  retained := fun p h => (List.mem_append.mp h).elim (a.retained p) (b.retained p)

/-- Align exact written constructors. A failed match grants no fact about the
source equality; in particular it does not convert subtyping into equality. -/
def compileMixedVisibleEqAux544 : (fuel : Nat) → (a b : TyTerm Nat) →
    Option (CheckedMixedVisibleEq544 (sameActualAuthoredValue544 a b))
  | fuel,a,b =>
    if eq : verifiedLiteralTypeTautology543 a b = true then
      some (liftPureVisibleEq544 (knownEqualVisibleValue544 eq))
    else
      match fuel,a,b with
      | f+1,.arrow a r b s,.arrow c t d u => do
        let head ← compileMixedVisibleEqAux544 f a c
        let tail ← compileMixedVisibleEqAux544 f b d
        pure (transportMixedVisibleEq544 (visible_arrow_equality_is_not_arrow_subtyping544 a b c d r s t u)
          (mixedVisibleConj544 head (mixedVisibleConj544 (liftPureVisibleEq544 (oneVisibleRow544 r t))
            (mixedVisibleConj544 tail (liftPureVisibleEq544 (oneVisibleRow544 s u))))))
      | f+1,.pair a b,.pair c d => do
        let head ← compileMixedVisibleEqAux544 f a c
        let tail ← compileMixedVisibleEqAux544 f b d
        pure (transportMixedVisibleEq544 (visible_product_equality_compares_both_actual_children544 a b c d)
          (mixedVisibleConj544 head tail))
      | f+1,.record n a b,.record k c d =>
        if same : n = k then do
          let head ← compileMixedVisibleEqAux544 f a c
          let tail ← compileMixedVisibleEqAux544 f b d
          pure (transportMixedVisibleEq544 (fun m => (visible_record_equality_compares_payload_and_tail_after_the_label544
            n k a b c d m).trans (by simp [same])) (mixedVisibleConj544 head tail))
        else none
      | f+1,.recordDefault n a b,.recordDefault k c d =>
        if same : n = k then do
          let head ← compileMixedVisibleEqAux544 f a c
          let tail ← compileMixedVisibleEqAux544 f b d
          pure (transportMixedVisibleEq544 (fun m => (visible_record_default_equality_compares_source_then_fallback544
            n k a b c d m).trans (by simp [same])) (mixedVisibleConj544 head tail))
        else none
      | f+1,.variant n a,.variant k b =>
        if same : n = k then do
          let head ← compileMixedVisibleEqAux544 f a b
          pure (transportMixedVisibleEq544 (fun m => (visible_variant_equality_compares_label_and_actual_payload544
            n k a b m).trans (by simp [same])) head)
        else none
      | f+1,.union a b,.union c d => do
        let head ← compileMixedVisibleEqAux544 f a c
        let tail ← compileMixedVisibleEqAux544 f b d
        pure (transportMixedVisibleEq544 (visible_union_equality_preserves_the_literal_order_of_its_children544 a b c d)
          (mixedVisibleConj544 head tail))
      | f+1,.inter a b,.inter c d => do
        let head ← compileMixedVisibleEqAux544 f a c
        let tail ← compileMixedVisibleEqAux544 f b d
        pure (transportMixedVisibleEq544 (visible_intersection_equality_preserves_the_literal_order_of_its_children544 a b c d)
          (mixedVisibleConj544 head tail))
      | _,a,b => if h : visibleValueEqRowIndependent544 (a,b) then some (oneRetainedVisibleEq544 a b h) else none


def readMixedVisibleValueEq544 (a b : TyTerm Nat) : Option MixedVisibleData544 :=
  let a := desugarRequiredValue541 a
  let b := desugarRequiredValue541 b
  (compileMixedVisibleEqAux544 (max (nestedVisibleValueDepth544 a) (nestedVisibleValueDepth544 b) + 1)
    a b).map (·.data)

theorem mixed_visible_value_reader_is_exact_and_certifies_every_retained_value_equation544
    {a b : TyTerm Nat} {data : MixedVisibleData544}
    (ready : readMixedVisibleValueEq544 a b = some data) :
    (∀ m, MixedVisibleMeaning544 m data ↔ sameActualAuthoredValue544 a b m) ∧
      (∀ p ∈ data.2, visibleValueEqRowIndependent544 p) := by
  unfold readMixedVisibleValueEq544 at ready
  obtain ⟨p,_,eq⟩ := Option.map_eq_some_iff.mp ready
  subst data
  refine ⟨fun m => ?_,p.retained⟩
  simpa only [sameActualAuthoredValue544,
    required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541 m] using (p.exact m).symm

end Yulang.G21OriginalKind535
