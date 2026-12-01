import Yulang.GeneralDeclarativeI65I74G21CertifiedPresentationOriginalAnswers549
import Yulang.GeneralDeclarativeI65I74G21UniquenessOfPackedCaptureEffects548

namespace Yulang.G21OriginalKind535.FixedEffect545

theorem two_presentations_of_the_same_preserved_arrow_have_identical_type_codes_and_effect_predicates
    (a b : ResolvedArrowBinding) (value : a.meaning = b.meaning) :
    a.inputType = b.inputType ∧ a.outputType = b.outputType ∧
      a.incoming.row = b.incoming.row ∧ a.outgoing.row = b.outgoing.row := by
  have fields := CommonNominalSyntax.Layer.arrow.inj value
  exact ⟨grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
      (CommonNominalSyntax.State.node.inj fields.1),
    grounded_payload_codes_are_injective_in_the_original_type_syntax _ _
      (CommonNominalSyntax.State.node.inj fields.2.2.1),fields.2.1,fields.2.2.2⟩

theorem duplicate_certified_presentations_cannot_disagree_about_the_original_type_or_effects
    (db : ResolvedBindingDatabase) {seed : AuthoredAssignment541} (valid : db.AgreesWith seed)
    (n : Nat) (a b : ResolvedArrowBinding) (ha : (n,a) ∈ db) (hb : (n,b) ∈ db) :
    a.inputType = b.inputType ∧ a.outputType = b.outputType ∧
      a.incoming.row = b.incoming.row ∧ a.outgoing.row = b.outgoing.row :=
  two_presentations_of_the_same_preserved_arrow_have_identical_type_codes_and_effect_predicates a b
    ((valid _ ha).symm.trans (valid _ hb))

theorem two_successful_searches_for_the_same_written_pair_yield_the_same_actual_effect_rows
    {seed : AuthoredAssignment541} (k : CapturedArrow) (a b : LocalCaptureEvidence seed k) :
    (∀ o, o ∈ a.rows.1 ↔ o ∈ b.rows.1) ∧ (∀ o, o ∈ a.rows.2 ↔ o ∈ b.rows.2) := by
  obtain ⟨ins,outs⟩ := the_two_effect_rows_of_a_fixed_original_capture_are_uniquely_determined
    k seed (occurrencePairRows a.rows) (occurrencePairRows b.rows) a.exactCapture b.exactCapture
  constructor
  · intro o
    exact Iff.of_eq (congrFun ins o)
  · intro o
    exact Iff.of_eq (congrFun outs o)

end Yulang.G21OriginalKind535.FixedEffect545
