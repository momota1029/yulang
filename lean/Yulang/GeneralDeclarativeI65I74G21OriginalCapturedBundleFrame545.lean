import Yulang.GeneralDeclarativeI65I74G21ReadCapturedEffectBundle545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom All)

def bundleFrameData (s : State) : Option (List CapturedArrow × List UnionRowConstraint541 × List (Atom Nat)) := do
  let ks ← readCapturedBundle s.current.visible
  let (rows,values) ← readCheckedLatticeAtomList543 (authoredNormalAtoms540 s)
  pure (ks,rows,values)

def bundlePremises (ks : List CapturedArrow) (cs : List UnionRowConstraint541) : Constraints :=
  lowerSourceRows cs ++ combineFixed 0 ks

theorem bundle_frame_reads_original_visible_and_ordinary
    {s : State} {ks : List CapturedArrow} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)}
    (ready : bundleFrameData s = some (ks,cs,kept)) :
    readCapturedBundle s.current.visible = some ks ∧
      readCheckedLatticeAtomList543 (authoredNormalAtoms540 s) = some (cs,kept) := by
  unfold bundleFrameData at ready
  obtain ⟨spec,yes,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨⟨rows,values⟩,normal,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  exact ⟨yes,normal⟩

theorem every_original_fit_checks_all_disjoint_bundle_rows
    {s : State} {seed m : Model} {ks : List CapturedArrow} {f : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : bundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment f 0 ks) (old : ScopedFit s seed m) :
    fits (bundlePremises ks cs) (fun n => (m.assignment n).2) f := by
  obtain ⟨vr,norm⟩ := bundle_frame_reads_original_visible_and_ordinary data
  have atoms := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 norm
  have raw := (atoms.1 m.assignment).mp old.1.1.1.1.1
  have view := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues old.1.1.2
  exact (fixed_constraints_append _ _ _ _).mpr
    ⟨(ordinary_row_lowering_preserves_the_old_written_conjunction cs m.assignment f).mpr raw.2,
     (compiled_bundle_is_exactly_the_original_visible_agreement_in_the_given_value_frame vr cap old.2).mpr view⟩

theorem every_disjoint_bundle_solution_reconstructs_the_original_value_frame
    {s : State} {seed : Model} {ks : List CapturedArrow} {f r : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : bundleFrameData s = some (ks,cs,kept))
    (cap : knownCapturedEffects seed.assignment f 0 ks)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (rowOk : fits (bundlePremises ks cs) r f) :
    ScopedFit s seed (rebuildCaptured s seed r) ∧ (rebuildCaptured s seed r).nativeSyntax = seed.nativeSyntax := by
  obtain ⟨vr,norm⟩ := bundle_frame_reads_original_visible_and_ordinary data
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
    (compiled_bundle_is_exactly_the_original_visible_agreement_in_the_given_value_frame vr cap vals).mp visible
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

end Yulang.G21OriginalKind535.FixedEffect545
