import Yulang.GeneralDeclarativeI65I74G07ExactReportNumbers564
import Yulang.GeneralDeclarativeI65I74G08SharedCatalogue564

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open ResidualScope508 (ReadActualEvents509)

/-- Keeping the same source catalogue does not change the literal body or
Where/B6 replay. The independent frame and body identify the same object. -/
theorem one_finite_original_catalogue_supplies_each_exact_grouped_body_and_where564
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (identified : f.decl.Identified)
    (vis : Nat) (reports : List FrozenGroupReport521) (children : ReadActualEvents509 p)
    (r : Checker408.Result) (b : BodyFromFrozenGroups521 s f vis reports)
    (initial : ExactPlainRootWithOriginalWhere518 children b.body r) :
    ∃ wires fc, wires.map Prod.fst = reports ∧ (∀ w ∈ wires, w ∈ sharedFrozenCatalogue564 s) ∧
      checkFrozenGroupBodyReport521 s f identified vis wires children r fc = true := by
  obtain ⟨wires,original,inside,has⟩ :=
    each_original_argument_tape_replays_entirely_from_the_same_finite_catalogue564 b.tape
  obtain ⟨tape,seen⟩ := Option.isSome_iff_exists.mp has
  have counts : 0 < wires.length ∧ wires.length = p.old.root.demand.arguments.length ∧
      wires.length = f.decl.head.length := by
    have same := congrArg List.length original
    simp only [List.length_map] at same
    exact ⟨same.symm ▸ b.nonempty,same.trans b.argumentCount,same.trans b.headCount⟩
  have readBody : readLiteralG08Body518 f identified = some b.body := by
    simpa only [b.exactFrame] using each_genuine_body_replays_the_old_typed_atlas_without_an_output_witness518 b.body
  obtain ⟨code,checked⟩ :=
    (plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518 children b.body r).mpr initial
  refine ⟨wires,code,original,inside,?_⟩
  unfold checkFrozenGroupBodyReport521
  have body : ∃ a, readBodyFromFrozenGroups521 s f identified vis wires = some a ∧ a.body = b.body := by
    unfold readBodyFromFrozenGroups521
    simp only [dite_eq_left counts,seen,bind,Option.bind]
    split
    · rename_i no
      rw [readBody] at no
      cases no
    · rename_i actual h
      exact ⟨_,rfl,Option.some.inj (h.symm.trans readBody)⟩
  obtain ⟨a,ran,unchanged⟩ := body
  simpa [ran,unchanged] using checked

/-- The fixed original G08 catalogue proposition, without additional
premises on a specific frame or report. No election is asserted. -/
theorem original_finite_catalogue_producer_holds564 : G08OriginalCatalogueProducer522 := by
  intro _ p s
  refine ⟨sharedFrozenCatalogue564 s,each_shared_catalogue_entry_has_original_authority564 s,?_⟩
  intro f vis reports b children r exactReport
  exact one_finite_original_catalogue_supplies_each_exact_grouped_body_and_where564
    s f (b.exactFrame ▸ b.body.identified) vis reports children r b exactReport

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502

/-- I-109 stage 4, the unchanged fixed C563 goal. The G07 half is an
existence argument with a countable lookup; the G08 half is a finite
checked enumeration of actual source material before any report. -/
theorem fixed_original_g07_g08_supply_goal_holds564 : OriginalG07G08SupplyGoal563 :=
  ⟨ResidualScope508.original_split_source_producer_holds564,
   WholeMerge517.original_finite_catalogue_producer_holds564⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
