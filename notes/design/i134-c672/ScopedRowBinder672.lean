import RelayConstraint672

namespace Dots.I134.C672.Scoped
open Dots.I134.C672 Dots.I134.C672.RelayFlow Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask Yulang.Effects

/-- Meaningful only within one original immutable bundle: the spelling is
additional provenance, not what determines the source declaration. -/
structure Slot where
  file : String
  lo : Nat
  hi : Nat
  spelling : Bytes
  deriving DecidableEq, Repr

def sourceSlot (i : Ingress.Ingress) : Slot :=
  let lower := compile i
  ⟨lower.file,lower.declared.lo,lower.declared.hi,lower.parameter⟩

abbrev Values := Slot → Yulang.Effects.Row RelayFlow.Key

def linked (i : Ingress.Ingress) (assignment : Values) : Prop :=
  RowSubset (Dots.I134.C672.Row.exactRow i.bindingRow) (assignment (sourceSlot i))

def checkLinked (i : Ingress.Ingress) (assignment : Values) : Bool :=
  check (compile i) (fun _ => assignment (sourceSlot i))

theorem link_exactly_factors_through_original_declared_slot
    (i : Ingress.Ingress) (a : Values) : checkLinked i a = true ↔ linked i a := by
  rw [checkLinked,check_iff_row_subset]
  simp [linked,Solves,compile,expression_evaluates_to_precise_source_row,RowExpr.eval]

def assignTwo (s₁ s₂ : Slot) (first second : Yulang.Effects.Row RelayFlow.Key) : Values :=
  fun s => if s = s₁ then first else if s = s₂ then second else []

theorem distinct_physical_slots_have_all_independent_assignments
    (s₁ s₂ : Slot) (different : s₁ ≠ s₂) (a b : Yulang.Effects.Row RelayFlow.Key) :
    ∃ env : Values, env s₁ = a ∧ env s₂ = b :=
  ⟨assignTwo s₁ s₂ a b, by simp [assignTwo], by simp [assignTwo,Ne.symm different]⟩

theorem plain_spelling_cannot_represent_two_physical_assignments
    (s₁ s₂ : Slot) (same : s₁.spelling = s₂.spelling)
    (a b : Yulang.Effects.Row RelayFlow.Key) (different : a ≠ b) :
    ¬ ∃ env : RowVal, env s₁.spelling = a ∧ env s₂.spelling = b := by
  rintro ⟨env,ea,eb⟩
  exact different (ea.symm.trans ((congrArg env same).trans eb))

theorem two_occurrences_same_header_binder_share_one_slot
    (i j : Ingress.Ingress)
    (sameHeader : i.header = j.header)
    (samePosition : i.headerBlock.origin = j.headerBlock.origin) :
    sourceSlot i = sourceSlot j := by
  simp [sourceSlot,compile,relocate,sameHeader,samePosition]

theorem distinct_header_start_separates_the_same_spelling
    (i j : Ingress.Ingress) (same : i.header = j.header)
    (different : i.headerBlock.origin.lo ≠ j.headerBlock.origin.lo) :
    sourceSlot i ≠ sourceSlot j := by
  intro eq
  have e := congrArg Slot.lo eq
  simp only [sourceSlot,compile,relocate,same] at e
  omega

theorem two_distinct_slots_do_not_steal_each_others_membership
    (i j : Ingress.Ingress) (a b : Yulang.Effects.Row RelayFlow.Key) :
    linked i (assignTwo (sourceSlot i) (sourceSlot j) a b) ↔
      RowSubset (Dots.I134.C672.Row.exactRow i.bindingRow) a := by
  simp [linked,assignTwo]

theorem second_slot_checks_its_own_row_not_the_first
    (i j : Ingress.Ingress) (different : sourceSlot i ≠ sourceSlot j) (a b : Yulang.Effects.Row RelayFlow.Key) :
    linked j (assignTwo (sourceSlot i) (sourceSlot j) a b) ↔
      RowSubset (Dots.I134.C672.Row.exactRow j.bindingRow) b := by
  simp [linked,assignTwo,Ne.symm different]

#print axioms link_exactly_factors_through_original_declared_slot
#print axioms distinct_physical_slots_have_all_independent_assignments
#print axioms plain_spelling_cannot_represent_two_physical_assignments
#print axioms two_occurrences_same_header_binder_share_one_slot
#print axioms distinct_header_start_separates_the_same_spelling
#print axioms two_distinct_slots_do_not_steal_each_others_membership
#print axioms second_slot_checks_its_own_row_not_the_first
end Dots.I134.C672.Scoped
