import Yulang.GeneralDeclarativeI65I74G21ReadOriginalCapturedArrow545
import Yulang.GeneralDeclarativeI65I74G21RetainedValueSeedFrame543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom All)
open Core.PresenceGeneration (RowTerm)

def capturedPremises (k : CapturedArrow) (cs : List UnionRowConstraint541) : Constraints :=
  lowerSourceRows cs ++ k.constraints

def ScopedFit (s : State) (seed m : Model) : Prop := Fits s m ∧ remainValues seed.assignment m.assignment

theorem fixed_constraints_append (cs ds : Constraints) (r f : Rows) :
    fits (cs ++ ds) r f ↔ fits cs r f ∧ fits ds r f := by
  constructor
  · intro all
    exact ⟨fun p h => all p (List.mem_append_left _ h),fun p h => all p (List.mem_append_right _ h)⟩
  · rintro ⟨a,b⟩ p h
    exact (List.mem_append.mp h).elim (a p) (b p)

theorem every_scoped_original_fit_checks_its_derived_fixed_row_constraints
    {s : State} {seed m : Model} {k : CapturedArrow} {f : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment f) (old : ScopedFit s seed m) :
    fits (capturedPremises k cs) (fun n => (m.assignment n).2) f := by
  obtain ⟨vr,norm⟩ := captured_frame_reads_only_the_actual_visible_and_normal_ordinary_constraints data
  obtain ⟨original,a,b⟩ := captured_reader_preserves_the_original_header_place_and_payload vr
  have atoms := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 norm
  have raw := (atoms.1 m.assignment).mp old.1.1.1.1.1
  have view := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues old.1.1.2
  rw [original] at view
  exact (fixed_constraints_append _ _ _ _).mpr
    ⟨(ordinary_row_lowering_preserves_the_old_written_conjunction cs m.assignment f).mpr raw.2,
     (read_captured_arrow_constraints_are_exact_in_the_preserved_value_frame k a b cap old.2).mpr view⟩

def rebuildCaptured (s : State) (seed : Model) (r : Rows) : Model :=
  restoreFullUnionFrameModel542 s seed (fun n => ((seed.assignment n).1,r n))

theorem every_solution_in_the_captured_frame_reconstructs_a_scoped_original_fit
    {s : State} {seed : Model} {k : CapturedArrow} {f r : Rows} {cs : List UnionRowConstraint541}
    {kept : List (Atom Nat)} (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment f)
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (rowOk : fits (capturedPremises k cs) r f) :
    ScopedFit s seed (rebuildCaptured s seed r) ∧ (rebuildCaptured s seed r).nativeSyntax = seed.nativeSyntax := by
  obtain ⟨vr,norm⟩ := captured_frame_reads_only_the_actual_visible_and_normal_ordinary_constraints data
  obtain ⟨original,a,b⟩ := captured_reader_preserves_the_original_header_place_and_payload vr
  have split := every_checked_lattice_split_is_semantically_exact_and_keeps_only_independent_atoms543 norm
  let updated := rowOnlyOverwrite542 seed r
  have vals : remainValues seed.assignment updated.assignment := fun _ => rfl
  obtain ⟨ordinary,visible⟩ := (fixed_constraints_append _ _ _ _).mp rowOk
  have acceptsValues : All CommonNominalFullCarrier.model updated.assignment kept := by
    intro atom member
    exact (every_kept_value_atom_survives_any_row_replacement_with_the_same_actual_values543
      (split.2 atom member) seed.assignment updated.assignment vals).mp
      (seedOk.1.1.1.1 atom member)
  have agrees : AuthoredViewAgreement540 updated.assignment s.current.visible := by
    rw [original]
    exact (read_captured_arrow_constraints_are_exact_in_the_preserved_value_frame k a b cap vals).mp visible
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
