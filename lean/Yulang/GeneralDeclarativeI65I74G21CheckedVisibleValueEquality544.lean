import Yulang.GeneralDeclarativeI65I74G21UnionRequiredViewFence542
import Yulang.GeneralDeclarativeI65I74G21LiteralValueAtomErasure543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)

def sameActualAuthoredValue544 (a b : TyTerm Nat) (m : AuthoredAssignment541) : Prop :=
  a.eval CommonNominalFullCarrier.model m = b.eval CommonNominalFullCarrier.model m

def sameActualAuthoredRow544 (a b : RowTerm Nat) (m : AuthoredAssignment541) : Prop :=
  a.eval CommonNominalFullCarrier.model m = b.eval CommonNominalFullCarrier.model m

structure CheckedVisibleEq544 (source : AuthoredAssignment541 → Prop) where
  rows : FullUnionViewPairs542
  exact : ∀ m, source m ↔ FullUnionPairsHold542 m rows

def transportVisibleEq544 {p q : AuthoredAssignment541 → Prop} (pq : ∀ m, p m ↔ q m)
    (packet : CheckedVisibleEq544 q) : CheckedVisibleEq544 p :=
  ⟨packet.rows,fun m => (pq m).trans (packet.exact m)⟩

def visibleConj544 {p q : AuthoredAssignment541 → Prop}
    (a : CheckedVisibleEq544 p) (b : CheckedVisibleEq544 q) :
    CheckedVisibleEq544 (fun m => p m ∧ q m) where
  rows := a.rows ++ b.rows
  exact := fun m => by
    rw [a.exact m,b.exact m]
    constructor
    · rintro ⟨l,r⟩ x member
      exact (List.mem_append.mp member).elim (l x) (r x)
    · intro all
      exact ⟨fun x hx => all x (List.mem_append_left _ hx),fun x hx => all x (List.mem_append_right _ hx)⟩

def oneVisibleRow544 (a b : RowTerm Nat) : CheckedVisibleEq544 (sameActualAuthoredRow544 a b) where
  rows := [(a,b)]
  exact := fun m => by
    constructor
    · intro same p hp
      obtain rfl := List.mem_singleton.mp hp
      exact same
    · intro yes
      exact yes _ (List.Mem.head _)

def knownEqualVisibleValue544 {a b : TyTerm Nat} (h : verifiedLiteralTypeTautology543 a b = true) :
    CheckedVisibleEq544 (sameActualAuthoredValue544 a b) where
  rows := []
  exact := fun m => by
    constructor
    · intro _ _ impossible
      cases impossible
    · intro _
      exact a_verified_literal_type_tautology_preserves_the_same_actual_value_under_every_assignment543 h m

theorem visible_arrow_equality_is_not_arrow_subtyping544
    (a b c d : TyTerm Nat) (r s t u : RowTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.arrow a r b s) (.arrow c t d u) m ↔
      sameActualAuthoredValue544 a c m ∧ sameActualAuthoredRow544 r t m ∧
      sameActualAuthoredValue544 b d m ∧ sameActualAuthoredRow544 s u m := by
  simp [sameActualAuthoredValue544,sameActualAuthoredRow544,TyTerm.eval,
    CommonNominalFullCarrier.model,CommonNominalFullCarrier.arrow]

theorem visible_product_equality_compares_both_actual_children544
    (a b c d : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.pair a b) (.pair c d) m ↔
      sameActualAuthoredValue544 a c m ∧ sameActualAuthoredValue544 b d m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model,CommonNominalFullCarrier.pair]

theorem visible_record_equality_compares_payload_and_tail_after_the_label544
    (n k : Nat) (a b c d : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.record n a b) (.record k c d) m ↔
      n = k ∧ sameActualAuthoredValue544 a c m ∧ sameActualAuthoredValue544 b d m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model,CommonNominalFullCarrier.record]

theorem visible_record_default_equality_compares_source_then_fallback544
    (n k : Nat) (a b c d : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.recordDefault n a b) (.recordDefault k c d) m ↔
      n = k ∧ sameActualAuthoredValue544 a c m ∧ sameActualAuthoredValue544 b d m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model,CommonNominalFullCarrier.recordDefault]

theorem visible_variant_equality_compares_label_and_actual_payload544
    (n k : Nat) (a b : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.variant n a) (.variant k b) m ↔
      n = k ∧ sameActualAuthoredValue544 a b m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model,CommonNominalFullCarrier.variant]

theorem visible_union_equality_preserves_the_literal_order_of_its_children544
    (a b c d : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.union a b) (.union c d) m ↔
      sameActualAuthoredValue544 a c m ∧ sameActualAuthoredValue544 b d m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model]

theorem visible_intersection_equality_preserves_the_literal_order_of_its_children544
    (a b c d : TyTerm Nat) (m : AuthoredAssignment541) :
    sameActualAuthoredValue544 (.inter a b) (.inter c d) m ↔
      sameActualAuthoredValue544 a c m ∧ sameActualAuthoredValue544 b d m := by
  simp [sameActualAuthoredValue544,TyTerm.eval,CommonNominalFullCarrier.model]

/-- Align exact written constructors. A failed match grants no fact about the
source equality; in particular it does not convert subtyping into equality. -/
def compileNestedVisibleEqAux544 : (fuel : Nat) → (a b : TyTerm Nat) →
    Option (CheckedVisibleEq544 (sameActualAuthoredValue544 a b))
  | fuel,a,b =>
    if eq : verifiedLiteralTypeTautology543 a b = true then
      some (knownEqualVisibleValue544 eq)
    else
      match fuel,a,b with
      | f+1,.arrow a r b s,.arrow c t d u => do
        let head ← compileNestedVisibleEqAux544 f a c
        let tail ← compileNestedVisibleEqAux544 f b d
        pure (transportVisibleEq544 (visible_arrow_equality_is_not_arrow_subtyping544 a b c d r s t u)
          (visibleConj544 head (visibleConj544 (oneVisibleRow544 r t)
            (visibleConj544 tail (oneVisibleRow544 s u)))))
      | f+1,.pair a b,.pair c d => do
        let head ← compileNestedVisibleEqAux544 f a c
        let tail ← compileNestedVisibleEqAux544 f b d
        pure (transportVisibleEq544 (visible_product_equality_compares_both_actual_children544 a b c d)
          (visibleConj544 head tail))
      | f+1,.record n a b,.record k c d =>
        if same : n = k then do
          let head ← compileNestedVisibleEqAux544 f a c
          let tail ← compileNestedVisibleEqAux544 f b d
          pure (transportVisibleEq544 (fun m => (visible_record_equality_compares_payload_and_tail_after_the_label544
            n k a b c d m).trans (by simp [same])) (visibleConj544 head tail))
        else none
      | f+1,.recordDefault n a b,.recordDefault k c d =>
        if same : n = k then do
          let head ← compileNestedVisibleEqAux544 f a c
          let tail ← compileNestedVisibleEqAux544 f b d
          pure (transportVisibleEq544 (fun m => (visible_record_default_equality_compares_source_then_fallback544
            n k a b c d m).trans (by simp [same])) (visibleConj544 head tail))
        else none
      | f+1,.variant n a,.variant k b =>
        if same : n = k then do
          let head ← compileNestedVisibleEqAux544 f a b
          pure (transportVisibleEq544 (fun m => (visible_variant_equality_compares_label_and_actual_payload544
            n k a b m).trans (by simp [same])) head)
        else none
      | f+1,.union a b,.union c d => do
        let head ← compileNestedVisibleEqAux544 f a c
        let tail ← compileNestedVisibleEqAux544 f b d
        pure (transportVisibleEq544 (visible_union_equality_preserves_the_literal_order_of_its_children544 a b c d)
          (visibleConj544 head tail))
      | f+1,.inter a b,.inter c d => do
        let head ← compileNestedVisibleEqAux544 f a c
        let tail ← compileNestedVisibleEqAux544 f b d
        pure (transportVisibleEq544 (visible_intersection_equality_preserves_the_literal_order_of_its_children544 a b c d)
          (visibleConj544 head tail))
      | _,_,_ => none

def nestedVisibleValueDepth544 : TyTerm Nat → Nat
  | .arrow a _ b _ | .pair a b | .union a b | .inter a b | .record _ a b | .recordDefault _ a b =>
    1 + max (nestedVisibleValueDepth544 a) (nestedVisibleValueDepth544 b)
  | .variant _ p | .required _ p => 1 + nestedVisibleValueDepth544 p
  | _ => 0

def readNestedVisibleEq544 (a b : TyTerm Nat) : Option FullUnionViewPairs542 :=
  let a := desugarRequiredValue541 a
  let b := desugarRequiredValue541 b
  (compileNestedVisibleEqAux544 (max (nestedVisibleValueDepth544 a) (nestedVisibleValueDepth544 b) + 1)
    a b).map (·.rows)

theorem nested_visible_value_reader_is_exact_in_every_original_assignment544
    {a b : TyTerm Nat} {rs : FullUnionViewPairs542}
    (ready : readNestedVisibleEq544 a b = some rs) (m : AuthoredAssignment541) :
    FullUnionPairsHold542 m rs ↔ sameActualAuthoredValue544 a b m := by
  unfold readNestedVisibleEq544 at ready
  obtain ⟨p,_,eq⟩ := Option.map_eq_some_iff.mp ready
  subst rs
  have h := (p.exact m).symm
  simpa only [sameActualAuthoredValue544,
    required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541 m] using h

end Yulang.G21OriginalKind535
