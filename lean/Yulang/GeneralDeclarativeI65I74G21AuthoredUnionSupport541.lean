import Yulang.GeneralDeclarativeI65I74G21DegenerateAuthoredRowShape541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm Comp)

abbrev AuthoredAssignment541 := Nat → Comp CommonNominalFullCarrier.model

theorem every_original_union_effect_occurrence_has_an_actual_written_contributor541
    (r : RowTerm Nat) (m : AuthoredAssignment541) (k : Common.Occurrence) :
    r.eval CommonNominalFullCarrier.model m k ↔
      ∃ name, authoredRowWrittenName541 r name ∧ (m name).2 k := by
  induction r with
  | empty =>
    change False ↔ ∃ name : Nat, False ∧ (m name).2 k
    simp
  | var n =>
    change (m n).2 k ↔ ∃ name : Nat, name = n ∧ (m name).2 k
    constructor
    · intro h
      exact ⟨n,rfl,h⟩
    · rintro ⟨name,rfl,h⟩
      exact h
  | join a b ha hb =>
    change (a.eval CommonNominalFullCarrier.model m k ∨ b.eval CommonNominalFullCarrier.model m k) ↔
      ∃ name, (authoredRowWrittenName541 a name ∨ authoredRowWrittenName541 b name) ∧ (m name).2 k
    constructor
    · rintro (left|right)
      · obtain ⟨n,h,member⟩ := ha.mp left
        exact ⟨n,Or.inl h,member⟩
      · obtain ⟨n,h,member⟩ := hb.mp right
        exact ⟨n,Or.inr h,member⟩
    · rintro ⟨n,(left|right),member⟩
      · exact Or.inl (ha.mpr ⟨n,left,member⟩)
      · exact Or.inr (hb.mpr ⟨n,right,member⟩)

def authoredProbeOccurrence541 : Common.Occurrence := (311,[2,-3])
def authoredNameProbe541 (name : Nat) : AuthoredAssignment541 :=
  fun n => (.base .int,fun k => n = name ∧ k = authoredProbeOccurrence541)

theorem checking_every_unconstrained_assignment_detects_exactly_written_row_support_inclusion541
    (a b : RowTerm Nat) :
    (∀ m : AuthoredAssignment541, Common.rowLe (a.eval CommonNominalFullCarrier.model m)
      (b.eval CommonNominalFullCarrier.model m)) ↔
      ∀ name, authoredRowWrittenName541 a name → authoredRowWrittenName541 b name := by
  constructor
  · intro every name inA
    let m := authoredNameProbe541 name
    have hit : a.eval CommonNominalFullCarrier.model m authoredProbeOccurrence541 :=
      (every_original_union_effect_occurrence_has_an_actual_written_contributor541 a m _).mpr
        ⟨name,inA,rfl,rfl⟩
    have got : b.eval CommonNominalFullCarrier.model m authoredProbeOccurrence541 :=
      every m _ hit
    obtain ⟨n,inB,atProbe⟩ :=
      (every_original_union_effect_occurrence_has_an_actual_written_contributor541 b m _).mp got
    have same : n = name := atProbe.1
    exact same ▸ inB
  · intro support m k h
    obtain ⟨name,inA,member⟩ :=
      (every_original_union_effect_occurrence_has_an_actual_written_contributor541 a m k).mp h
    exact (every_original_union_effect_occurrence_has_an_actual_written_contributor541 b m k).mpr
      ⟨name,support name inA,member⟩

theorem actual_union_row_equality_in_every_unconstrained_assignment_is_exact_written_support_equality541
    (a b : RowTerm Nat) :
    (∀ m : AuthoredAssignment541, a.eval CommonNominalFullCarrier.model m =
      b.eval CommonNominalFullCarrier.model m) ↔
      ∀ name, authoredRowWrittenName541 a name ↔ authoredRowWrittenName541 b name := by
  let incl := checking_every_unconstrained_assignment_detects_exactly_written_row_support_inclusion541
  constructor
  · intro equal
    have left := (incl a b).mp (fun m => by rw [equal m]; exact Common.rowLe_refl _)
    have right := (incl b a).mp (fun m => by rw [equal m]; exact Common.rowLe_refl _)
    exact fun k => ⟨left k,right k⟩
  · intro eq m
    exact Common.rowLe_antisymm ((incl a b).mpr (fun k => (eq k).mp) m)
      ((incl b a).mpr (fun k => (eq k).mpr) m)

end Yulang.G21OriginalKind535
