import Yulang.GeneralDeclarativeI65I74G21ExecutableFixedEffectCounterfit545
import Yulang.GeneralDeclarativeI65I74G21MixedVisibleValueCompiler544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm RowTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)
open Common (rowLe rowLe_antisymm)

structure CapturedArrow where
  place : Nat
  tag : Nat
  name : Nat
  valueName : Nat
  domain : TyTerm Nat
  codomain : TyTerm Nat
  incoming : RowTerm Nat
  outgoing : RowTerm Nat

def CapturedArrow.before (k : CapturedArrow) : AuthoredNominal :=
  ⟨k.place,k.tag,k.name,[.value (.var k.valueName)]⟩

def CapturedArrow.after (k : CapturedArrow) : AuthoredNominal :=
  ⟨k.place,k.tag,k.name,[.value (.arrow k.domain k.incoming k.codomain k.outgoing)]⟩

def CapturedArrow.views (k : CapturedArrow) : List AuthoredNominal := [k.before,k.after]

def remainValues (s m : AuthoredAssignment541) : Prop := ∀ n, (s n).1 = (m n).1

def CapturedArrow.assigns (k : CapturedArrow) (seed : AuthoredAssignment541) (f : Rows) : Prop :=
  (seed k.valueName).1 =
    CommonNominalFullCarrier.arrow (k.domain.eval CommonNominalFullCarrier.model seed) (f 0)
      (k.codomain.eval CommonNominalFullCarrier.model seed) (f 1)

def lowerSourceRow : RowTerm Nat → Term
  | .empty => .empty
  | .var n => .free n
  | .join a b => .join (lowerSourceRow a) (lowerSourceRow b)

theorem original_row_lowering_keeps_every_occurrence
    (r : RowTerm Nat) (m : AuthoredAssignment541) (f : Rows) :
    (lowerSourceRow r).rows (fun n => (m n).2) f = r.eval CommonNominalFullCarrier.model m := by
  induction r with
  | empty => rfl
  | var n => rfl
  | join l r hl hr => exact by change Common.rowJoin _ _ = Common.rowJoin _ _; rw [hl,hr]

def CapturedArrow.constraints (k : CapturedArrow) : Constraints :=
  [(lowerSourceRow k.incoming,.fixed 0),(.fixed 0,lowerSourceRow k.incoming),
   (lowerSourceRow k.outgoing,.fixed 1),(.fixed 1,lowerSourceRow k.outgoing)]

theorem fixed_arrow_view_equality_is_exactly_the_two_captured_effect_equalities
    (k : CapturedArrow) {seed m : AuthoredAssignment541} {f : Rows}
    (domainIndependent : valueHasNoWrittenRowVariables543 k.domain = true)
    (codomainIndependent : valueHasNoWrittenRowVariables543 k.codomain = true)
    (cap : k.assigns seed f) (same : remainValues seed m) :
    authoredCanonicalValue540 m k.before = authoredCanonicalValue540 m k.after ↔
     (k.incoming.eval CommonNominalFullCarrier.model m = f 0 ∧
      k.outgoing.eval CommonNominalFullCarrier.model m = f 1) := by
  have d := a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
    seed m same k.domain domainIndependent
  have r := a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543
    seed m same k.codomain codomainIndependent
  have capture := (same k.valueName).symm.trans cap
  simp only [authoredCanonicalValue540,CapturedArrow.before,CapturedArrow.after,List.map_cons,List.map_nil,evaluate,
    Value.mk.injEq,true_and,List.cons.injEq,Sum.inl.injEq,TyTerm.eval]
  rw [capture,d,r]
  simp only [CommonNominalFullCarrier.model,CommonNominalFullCarrier.arrow,CommonNominalSyntax.Layer.arrow.injEq,true_and,and_true]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem same_place_literal_pair_agreement_is_exactly_the_one_written_equality
    (k : CapturedArrow) (m : AuthoredAssignment541) :
    AuthoredViewAgreement540 m k.views ↔
      authoredCanonicalValue540 m k.before = authoredCanonicalValue540 m k.after := by
  constructor
  · intro agreed
    exact agreed _ (List.Mem.head _) _ (List.Mem.tail _ (List.Mem.head _)) rfl
  · intro eq a ha b hb _
    change a ∈ [k.before,k.after] at ha
    change b ∈ [k.before,k.after] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact eq
    · exact eq.symm
    · rfl

theorem read_captured_arrow_constraints_are_exact_in_the_preserved_value_frame
    (k : CapturedArrow) {seed m : AuthoredAssignment541} {f : Rows}
    (domainIndependent : valueHasNoWrittenRowVariables543 k.domain = true)
    (codomainIndependent : valueHasNoWrittenRowVariables543 k.codomain = true)
    (cap : k.assigns seed f) (same : remainValues seed m) :
    fits k.constraints (fun n => (m n).2) f ↔ AuthoredViewAgreement540 m k.views := by
  rw [same_place_literal_pair_agreement_is_exactly_the_one_written_equality,
    fixed_arrow_view_equality_is_exactly_the_two_captured_effect_equalities k domainIndependent codomainIndependent cap same]
  simp only [fits,CapturedArrow.constraints,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    have a := h _ (Or.inl rfl)
    have b := h _ (Or.inr (Or.inl rfl))
    have c := h _ (Or.inr (Or.inr (Or.inl rfl)))
    have d := h _ (Or.inr (Or.inr (Or.inr rfl)))
    simp only [Term.rows,original_row_lowering_keeps_every_occurrence] at a b c d
    exact ⟨rowLe_antisymm a b,rowLe_antisymm c d⟩
  · rintro ⟨ha,hb⟩ e (rfl|rfl|rfl|rfl) <;>
      simp [Term.rows,original_row_lowering_keeps_every_occurrence,ha,hb,Common.rowLe_refl]

end Yulang.G21OriginalKind535.FixedEffect545
