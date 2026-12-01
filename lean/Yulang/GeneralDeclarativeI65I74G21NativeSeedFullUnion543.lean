import Yulang.GeneralDeclarativeI65I74G21LiteralValueAtomErasure543
import Yulang.GeneralDeclarativeI65I74G21UnionRequiredViewFence542
import Yulang.GeneralDeclarativeI65I74G21UnionSimultaneousWitness542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (RowTerm)
open GeneralDeclarativeWitnessDeclaredState357 (Seen)

def nativeSeedFrame543 (s : State) : State :=
  let normal := {s.current.ordinary.normal with ordinary := []}
  let ordinary := {s.current.ordinary with normal := normal}
  {s with current := {s.current with ordinary := ordinary, visible := []}}

theorem every_original_full_fit_is_a_seed_of_the_retained_native_frame543
    {s : State} {m : Model} (fit : Fits s m) : Fits (nativeSeedFrame543 s) m := by
  refine ⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩
  · intro a h
    cases h
  · intro v h
    cases h

def compileNativeSeedUnionFrame543 (s : State) : Option (List UnionRowConstraint541) := do
  let base ← readUnionAtomsWithLiteralTautologies543 (authoredNormalAtoms540 s)
  let vis ← compileUnionViewsAfterProvedRequiredDesugaring542 s.current.visible
  pure (base ++ unionPairInclusions542 vis)

theorem every_original_full_fit_satisfies_the_proved_tautology_aware_union_compilation543
    {s : State} {m : Model} {cs}
    (built : compileNativeSeedUnionFrame543 s = some cs) (fit : Fits s m) :
    ModelsActualUnionSlice541 cs m.assignment := by
  unfold compileNativeSeedUnionFrame543 at built
  obtain ⟨base,b,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨vis,v,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
  apply (actual_union_slice_fits_appended_constraints_iff_each_side_holds542 _ _ _).mpr
  refine ⟨(every_supported_original_atom_list_is_exactly_its_retained_union_constraints543 b m.assignment).mp
    fit.1.1.1.1,?_⟩
  apply (exact_union_pairs_hold_iff_both_directed_inclusions_hold542 m vis).mp
  exact (arbitrary_row_view_compilation_after_required_desugaring_checks_the_original_literal_values542 v m).mpr
    (an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2)

theorem a_structural_native_seed_and_fitting_rows_construct_a_genuine_original_full_fit543
    {s : State} {seed : Model} {cs} {a : AuthoredAssignment541}
    (built : compileNativeSeedUnionFrame543 s = some cs)
    (seedOk : Fits (nativeSeedFrame543 s) seed) (rowOk : ModelsActualUnionSlice541 cs a) :
    Fits s (restoreFullUnionFrameModel542 s seed a) := by
  unfold compileNativeSeedUnionFrame543 at built
  obtain ⟨base,b,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨vis,v,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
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
  have agreement : AuthoredViewAgreement540 updated.assignment s.current.visible :=
    (arbitrary_row_view_compilation_after_required_desugaring_checks_the_original_literal_values542 v updated).mp
      ((exact_union_pairs_hold_iff_both_directed_inclusions_hold542 updated vis).mpr (transfer _ viewOk))
  refine ⟨⟨⟨⟨?_,seedOk.1.1.1.2⟩,seedOk.1.1.2⟩,?_⟩,seedOk.2⟩
  · exact (every_supported_original_atom_list_is_exactly_its_retained_union_constraints543 b updated.assignment).mpr
      (transfer _ baseOk)
  · intro view member
    obtain ⟨value,found,tag,name,args⟩ :=
      canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agreement view member
    refine ⟨value,?_,tag,name,args⟩
    change (match canonicalAuthoredViews540 updated.assignment s.current.visible view.place with
      | some q => some q
      | none => updated.authoredValues view.place) = some value
    rw [found]

def zeroRowsForNativeSeed543 : AuthoredAssignment541 := authoredFlagProbe541 (fun _ => false)

theorem zero_rows_satisfy_every_emitted_union_inequality543 (cs : List UnionRowConstraint541) :
    ModelsActualUnionSlice541 cs zeroRowsForNativeSeed543 :=
  every_fitting_flag_assignment_lifts_to_an_actual_union_slice_model541
    (zero_flags_always_satisfy_all_pure_union_premises542 cs)

theorem native_seed_existence_is_exact_original_fit_existence_for_verified_union_frames543
    {s : State} {cs} (built : compileNativeSeedUnionFrame543 s = some cs) :
    (∃ m, Fits (nativeSeedFrame543 s) m) ↔ ∃ m, Fits s m := by
  constructor
  · rintro ⟨m,f⟩
    exact ⟨restoreFullUnionFrameModel542 s m zeroRowsForNativeSeed543,
      a_structural_native_seed_and_fitting_rows_construct_a_genuine_original_full_fit543
        built f (zero_rows_satisfy_every_emitted_union_inequality543 cs)⟩
  · rintro ⟨m,f⟩
    exact ⟨m,every_original_full_fit_is_a_seed_of_the_retained_native_frame543 f⟩

end Yulang.G21OriginalKind535
