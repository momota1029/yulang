import Yulang.GeneralDeclarativeI65I74G21ReadSharedCapturedPlaces546
import Yulang.GeneralDeclarativeI65I74G21OriginalCapturedBundleFrame545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom All)

def sharedBundleFrameData (s : State) : Option (List CapturedArrow × List UnionRowConstraint541 × List (Atom Nat)) := do
  let ks ← readAnyPlaceCaptured s.current.visible
  let (rows,values) ← readCheckedLatticeAtomList543 (authoredNormalAtoms540 s)
  pure (ks,rows,values)

theorem shared_bundle_frame_reads_every_original_visible_and_ordinary_cell
    {s : State} {ks : List CapturedArrow} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)}
    (ready : sharedBundleFrameData s = some (ks,cs,kept)) :
    readAnyPlaceCaptured s.current.visible = some ks ∧
      readCheckedLatticeAtomList543 (authoredNormalAtoms540 s) = some (cs,kept) := by
  unfold sharedBundleFrameData at ready
  obtain ⟨spec,yes,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨⟨rows,values⟩,normal,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  exact ⟨yes,normal⟩

theorem every_original_shared_place_fit_checks_rows_and_representatives
    {s : State} {seed m : Model} {ks : List CapturedArrow} {f : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : sharedBundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment f 0 ks) (old : ScopedFit s seed m) :
    fits (bundlePremises ks cs) (fun n => (m.assignment n).2) f ∧ samePlaceRepresentatives ks seed.assignment := by
  obtain ⟨vr,norm⟩ := shared_bundle_frame_reads_every_original_visible_and_ordinary_cell data
  have atoms := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 norm
  have raw := (atoms.1 m.assignment).mp old.1.1.1.1.1
  have view := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues old.1.1.2
  obtain ⟨holds,reps⟩ := (the_shared_place_reader_is_exact_with_the_actual_value_frame_check vr cap old.2).mp view
  exact ⟨(fixed_constraints_append _ _ _ _).mpr
    ⟨(ordinary_row_lowering_preserves_the_old_written_conjunction cs m.assignment f).mpr raw.2,holds⟩,reps⟩

theorem a_compatible_shared_place_solution_reconstructs_the_original_value_frame
    {s : State} {seed : Model} {ks : List CapturedArrow} {f r : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : sharedBundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment f 0 ks)
    (reps : samePlaceRepresentatives ks seed.assignment)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (rowOk : fits (bundlePremises ks cs) r f) :
    ScopedFit s seed (rebuildCaptured s seed r) ∧ (rebuildCaptured s seed r).nativeSyntax = seed.nativeSyntax := by
  obtain ⟨vr,norm⟩ := shared_bundle_frame_reads_every_original_visible_and_ordinary_cell data
  have split := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 norm
  let updated := rowOnlyOverwrite542 seed r
  have vals : remainValues seed.assignment updated.assignment := fun _ => rfl
  obtain ⟨ordinary,visible⟩ := (fixed_constraints_append _ _ _ _).mp rowOk
  have acceptsValues : All CommonNominalFullCarrier.model updated.assignment kept := by
    intro atom member
    exact (every_kept_value_atom_survives_any_row_replacement_with_the_same_actual_values543
      (split.2 atom member) seed.assignment updated.assignment vals).mp
      (seedOk.1.1.1.1 atom member)
  have agrees : AuthoredViewAgreement540 updated.assignment s.current.visible :=
    (the_shared_place_reader_is_exact_with_the_actual_value_frame_check vr cap vals).mpr ⟨visible,reps⟩
  refine ⟨⟨⟨⟨⟨⟨?_,seedOk.1.1.1.2⟩,seedOk.1.1.2⟩,?_⟩,seedOk.2⟩,vals⟩,rfl⟩
  · exact (split.1 updated.assignment).mpr ⟨acceptsValues,
      (ordinary_row_lowering_preserves_the_old_written_conjunction cs updated.assignment f).mp ordinary⟩
  · intro view member
    obtain ⟨val,found,tag,name,args⟩ :=
      canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agrees view member
    refine ⟨val,?_,tag,name,args⟩
    change (match canonicalAuthoredViews540 updated.assignment s.current.visible view.place with
      | some a => some a
      | none => updated.authoredValues view.place) = some val
    rw [found]

theorem original_shared_place_value_conflict_has_no_scoped_fit
    {s : State} {seed : Model} {ks : List CapturedArrow} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : sharedBundleFrameData s = some (ks,cs,kept))
    (conflict : ¬ samePlaceRepresentatives ks seed.assignment) :
    ¬ ∃ m, ScopedFit s seed m := by
  rintro ⟨m,old⟩
  have read := (shared_bundle_frame_reads_every_original_visible_and_ordinary_cell data).1
  have view := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues old.1.1.2
  exact (a_read_same_place_conflict_rejects_all_row_overwrites_not_only_one read old.2 conflict) view

end Yulang.G21OriginalKind535.FixedEffect545
