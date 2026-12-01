import Yulang.GeneralDeclarativeI65I74G21MixedVisibleSeedFrame544
import Yulang.GeneralDeclarativeI65I74G21ManyOriginalVisibleAnchors544
import Yulang.GeneralDeclarativeI65I74G21RetainedValueSeedFrame543
import Yulang.GeneralDeclarativeI65I74G21CheckedLatticeValueCompiler543
import Yulang.GeneralDeclarativeI65I74G21NativeSeedFullUnion543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom All)
open Core.PresenceGeneration (RowTerm)

open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure ExactOriginalVisibleCompiler544 where
  read : List AuthoredNominal → Option MixedVisibleData544
  exact : ∀ {vs : List AuthoredNominal} {d : MixedVisibleData544}, read vs = some d →
    (∀ m, MixedVisibleMeaning544 m d ↔ AuthoredViewAgreement540 m vs) ∧
    ∀ p ∈ d.2, visibleValueEqRowIndependent544 p

def manyOriginalAnchorCompiler544 (coords : List OriginalAnchorCoordinates544) :
    ExactOriginalVisibleCompiler544 :=
  ⟨fun vs => compileManyAnchoredOriginalVisible544 vs coords,
    multi_anchor_compilation_is_exact_for_the_unmodified_original_view_list544⟩

def compileCertifiedVisibleFrame544 (kernel : ExactOriginalVisibleCompiler544) (s : State) :
    Option MixedVisibleFrameData544 := do
  let (rows,kept) ← readCheckedLatticeAtomList543 (authoredNormalAtoms540 s)
  let vis ← kernel.read s.current.visible
  pure (rows ++ unionPairInclusions542 vis.1,kept,vis.2)

theorem every_original_fit_checks_the_certified_visible_projection544
    (kernel : ExactOriginalVisibleCompiler544) {s : State} {m : Model} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)} {vis : VisibleValuePairs544}
    (comp : compileCertifiedVisibleFrame544 kernel s = some (cs,kept,vis)) (fit : Fits s m) :
    MixedVisibleSeed544 s kept vis m ∧ ModelsActualUnionSlice541 cs m.assignment := by
  unfold compileCertifiedVisibleFrame544 at comp
  obtain ⟨⟨base,values⟩,b,rest⟩ := Option.bind_eq_some_iff.mp comp
  obtain ⟨⟨pairs,held⟩,v,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
  have certified := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 b
  obtain ⟨hasValues,hasRows⟩ := (certified.1 m.assignment).mp fit.1.1.1.1
  have visExact := kernel.exact v
  have viewOK := (visExact.1 m.assignment).mpr
    (an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2)
  refine ⟨⟨⟨⟨⟨⟨hasValues,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩,viewOK.2⟩,?_⟩
  · intro _ impossible
    cases impossible
  · exact (actual_union_slice_fits_appended_constraints_iff_each_side_holds542 _ _ _).mpr
      ⟨hasRows,(exact_union_pairs_hold_iff_both_directed_inclusions_hold542 m pairs).mp viewOK.1⟩

theorem every_certified_visible_projection_solution_rebuilds_an_actual_original_fit544
    (kernel : ExactOriginalVisibleCompiler544) {s : State} {seed : Model} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)} {vis : VisibleValuePairs544}
    {a : AuthoredAssignment541}
    (comp : compileCertifiedVisibleFrame544 kernel s = some (cs,kept,vis))
    (seedOk : MixedVisibleSeed544 s kept vis seed) (rowOk : ModelsActualUnionSlice541 cs a) :
    Fits s (restoreFullUnionFrameModel542 s seed a) := by
  unfold compileCertifiedVisibleFrame544 at comp
  obtain ⟨⟨base,values⟩,b,rest⟩ := Option.bind_eq_some_iff.mp comp
  obtain ⟨⟨pairs,held⟩,v,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
  have split := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 b
  obtain ⟨baseOk,viewOk⟩ :=
    (actual_union_slice_fits_appended_constraints_iff_each_side_holds542 _ _ _).mp rowOk
  let updated := rowOnlyOverwrite542 seed (fun n => (a n).2)
  have eval (r : RowTerm Nat) :
      r.eval CommonNominalFullCarrier.model updated.assignment = r.eval CommonNominalFullCarrier.model a :=
    evaluating_written_unions_uses_only_the_row_components542 updated.assignment a (fun _ => rfl) r
  have transfer (ps : List UnionRowConstraint541) (ok : ModelsActualUnionSlice541 ps a) :
      ModelsActualUnionSlice541 ps updated.assignment := by
    intro pair member
    rw [eval pair.1,eval pair.2]
    exact ok pair member
  have acceptsValues : All CommonNominalFullCarrier.model updated.assignment kept := by
    intro atom member
    exact (every_kept_value_atom_survives_any_row_replacement_with_the_same_actual_values543
      (split.2 atom member) seed.assignment updated.assignment (fun _ => rfl)).mp
      (seedOk.1.1.1.1.1 atom member)
  have visibleExact := kernel.exact v
  have acceptsVisible := (actual_retained_visible_value_equations_survive_row_replacement_with_identical_values544
    visibleExact.2 seed.assignment updated.assignment (fun _ => rfl)).mp seedOk.2
  have agrees : AuthoredViewAgreement540 updated.assignment s.current.visible :=
    (visibleExact.1 updated.assignment).mp
      ⟨(exact_union_pairs_hold_iff_both_directed_inclusions_hold542 updated pairs).mpr (transfer _ viewOk),acceptsVisible⟩
  refine ⟨⟨⟨⟨?_,seedOk.1.1.1.1.2⟩,seedOk.1.1.1.2⟩,?_⟩,seedOk.1.2⟩
  · exact (split.1 updated.assignment).mpr ⟨acceptsValues,transfer _ baseOk⟩
  · intro view member
    obtain ⟨value,found,tag,name,args⟩ :=
      canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agrees view member
    refine ⟨value,?_,tag,name,args⟩
    change (match canonicalAuthoredViews540 updated.assignment s.current.visible view.place with
      | some a => some a
      | none => updated.authoredValues view.place) = some value
    rw [found]

theorem certified_visible_seed_existence_matches_original_fitting_model_existence544
    (kernel : ExactOriginalVisibleCompiler544) {s : State} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)} {vis : VisibleValuePairs544}
    (comp : compileCertifiedVisibleFrame544 kernel s = some (cs,kept,vis)) :
    (∃ m, MixedVisibleSeed544 s kept vis m) ↔ ∃ m, Fits s m := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨restoreFullUnionFrameModel542 s m zeroRowsForNativeSeed543,
      every_certified_visible_projection_solution_rebuilds_an_actual_original_fit544
        kernel comp h (zero_rows_satisfy_every_emitted_union_inequality543 cs)⟩
  · rintro ⟨m,h⟩
    exact ⟨m,(every_original_fit_checks_the_certified_visible_projection544 kernel comp h).1⟩

end Yulang.G21OriginalKind535
