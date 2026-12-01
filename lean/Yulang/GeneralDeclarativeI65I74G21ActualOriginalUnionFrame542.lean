import Yulang.GeneralDeclarativeI65I74G21LiteralUnionArgReader542
import Yulang.GeneralDeclarativeI65I74G21OriginalUnionAtomReader542
import Yulang.GeneralDeclarativeI65I74G21UnionDistinctRoster541
import Yulang.GeneralDeclarativeI65I74G21AuthoredVisibleCore540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open CommonNominalConstraints (ArgumentTerm)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (RowTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate Seen)
open GeneralNominalCommonBridge (Assignment)

def FullUnionPairsHold542 (m : Assignment) (ps : FullUnionViewPairs542) : Prop :=
  ∀ p ∈ ps, p.1.eval CommonNominalFullCarrier.model m =
    p.2.eval CommonNominalFullCarrier.model m

theorem full_union_arguments_match_exact_evaluated_stored_arguments542
    {as bs : List (ArgumentTerm Nat)} {pairs : FullUnionViewPairs542}
    (ok : compileFullUnionAuthoredArgs542 as bs = some pairs) (m : Assignment) :
    FullUnionPairsHold542 m pairs ↔ as.map (evaluate m) = bs.map (evaluate m) := by
  have eval :
      literalUnionArgEval542 (fun t => t.eval CommonNominalFullCarrier.model m)
        (fun r => r.eval CommonNominalFullCarrier.model m) = evaluate m := by
    funext x
    cases x <;> rfl
  have certified := full_union_arguments_match_under_every_literal_evaluator542 ok
    (fun t => t.eval CommonNominalFullCarrier.model m) (fun r => r.eval CommonNominalFullCarrier.model m)
  rw [eval] at certified
  exact certified

def compileFullUnionAuthoredPair542 (a b : AuthoredNominal) : Option FullUnionViewPairs542 :=
  if a.place = b.place then
    if a.tag = b.tag ∧ a.name = b.name then
      compileFullUnionAuthoredArgs542 a.arguments b.arguments
    else none
  else some []

theorem full_union_read_checks_actual_same_slot_agreement542
    {a b : AuthoredNominal} {ps : FullUnionViewPairs542}
    (ok : compileFullUnionAuthoredPair542 a b = some ps) (m : Model) :
    FullUnionPairsHold542 m.assignment ps ↔ (a.place = b.place →
      authoredCanonicalValue540 m.assignment a = authoredCanonicalValue540 m.assignment b) := by
  by_cases same : a.place = b.place
  · by_cases headers : a.tag = b.tag ∧ a.name = b.name
    · have accepted : compileFullUnionAuthoredArgs542 a.arguments b.arguments = some ps := by
        simpa only [compileFullUnionAuthoredPair542,ite_eq_left same,ite_eq_left headers] using ok
      rw [full_union_arguments_match_exact_evaluated_stored_arguments542 accepted m.assignment]
      constructor
      · intro args _
        simp only [authoredCanonicalValue540,headers.1,headers.2,args]
      · intro h
        exact congrArg Value.arguments (h same)
    · simp [compileFullUnionAuthoredPair542,same,headers] at ok
  · have eq : [] = ps := Option.some.inj
      (by simpa only [compileFullUnionAuthoredPair542,ite_eq_right same] using ok)
    cases eq
    simp [FullUnionPairsHold542,same]

def collectFullUnionPairs542 {A : Type} (read : A → Option FullUnionViewPairs542) :
    List A → Option FullUnionViewPairs542
  | [] => some []
  | a :: as => do
    let head ← read a
    let tail ← collectFullUnionPairs542 read as
    pure (head ++ tail)

theorem collect_full_union_pairs_is_exact542
    {A : Type} {read : A → Option FullUnionViewPairs542} {as : List A} {ps : FullUnionViewPairs542}
    (ok : collectFullUnionPairs542 read as = some ps) (m : Model) (P : A → Prop)
    (one : ∀ a ∈ as, ∀ qs, read a = some qs → (FullUnionPairsHold542 m.assignment qs ↔ P a)) :
    FullUnionPairsHold542 m.assignment ps ↔ ∀ a ∈ as, P a := by
  induction as generalizing ps with
  | nil =>
    cases Option.some.inj ok
    simp [FullUnionPairsHold542]
  | cons a as ih =>
    unfold collectFullUnionPairs542 at ok
    obtain ⟨hd,readHd,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tl,readTl,finish⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj finish
    have h := one a (List.Mem.head _) hd readHd
    have t := ih readTl (fun b bm qs q => one b (List.Mem.tail _ bm) qs q)
    constructor
    · intro all b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h.mp (fun p h => all p (List.mem_append_left _ h))
      · exact t.mp (fun p h => all p (List.mem_append_right _ h)) b mem
    · intro all p mem
      rcases List.mem_append.mp mem with mem | mem
      · exact h.mpr (all a (List.Mem.head _)) p mem
      · exact t.mpr (fun b h => all b (List.Mem.tail _ h)) p mem

def compileFullUnionAuthoredVisible542 (vs : List AuthoredNominal) : Option FullUnionViewPairs542 :=
  collectFullUnionPairs542 (fun a => collectFullUnionPairs542 (compileFullUnionAuthoredPair542 a) vs) vs

theorem full_union_visible_compiler_preserves_actual_same_place_agreement542
    {vs : List AuthoredNominal} {pairs : FullUnionViewPairs542}
    (ok : compileFullUnionAuthoredVisible542 vs = some pairs) (m : Model) :
    FullUnionPairsHold542 m.assignment pairs ↔ AuthoredViewAgreement540 m.assignment vs := by
  exact collect_full_union_pairs_is_exact542 ok m
    (fun a => ∀ b ∈ vs, a.place = b.place → authoredCanonicalValue540 m.assignment a =
      authoredCanonicalValue540 m.assignment b) (fun a _ ps done =>
        collect_full_union_pairs_is_exact542 done m _
          (fun _ _ _ good => full_union_read_checks_actual_same_slot_agreement542 good m))

def rowOnlyOverwrite542 (before : Model) (rows : Nat → Common.Row) : Model :=
  {before with assignment := fun n => ((before.assignment n).1, rows n)}

theorem evaluating_written_unions_uses_only_the_row_components542
    (a b : AuthoredAssignment541) (same : ∀ n, (a n).2 = (b n).2) (r : RowTerm Nat) :
    r.eval CommonNominalFullCarrier.model a = r.eval CommonNominalFullCarrier.model b := by
  induction r with
  | empty => rfl
  | var n => exact same n
  | join left right ihL ihR =>
    change Common.rowJoin (left.eval CommonNominalFullCarrier.model a) (right.eval CommonNominalFullCarrier.model a) =
      Common.rowJoin (left.eval CommonNominalFullCarrier.model b) (right.eval CommonNominalFullCarrier.model b)
    rw [ihL, ihR]

theorem every_original_fit_projects_to_the_exact_read_union_constraints542
    {s : State} {m : Model} {cs : List UnionRowConstraint541}
    (ok : readOriginalUnionAtoms542 (s.current.ordinary.normal.ordinary) = some cs) (fit : Fits s m) :
    ModelsActualUnionSlice541 cs m.assignment := by
  intro c there
  have pre := (reading_original_row_atoms_is_exactly_writing_them_back542 _ _).mp ok
  have h := fit.1.1.1.1 (sourceUnionAtom542 c)
    (pre.symm ▸ List.mem_map.mpr ⟨c,there,rfl⟩)
  exact h

def unionPairInclusions542 (pairs : FullUnionViewPairs542) : List UnionRowConstraint541 :=
  pairs.flatMap (fun p => [p,(p.2,p.1)])

theorem exact_union_pairs_hold_iff_both_directed_inclusions_hold542
    (m : Model) (ps : FullUnionViewPairs542) :
    FullUnionPairsHold542 m.assignment ps ↔ ModelsActualUnionSlice541 (unionPairInclusions542 ps) m.assignment := by
  constructor
  · intro both c hc
    obtain ⟨p,member,h⟩ := List.mem_flatMap.mp hc
    have same := both p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [same]
      exact Common.rowLe_refl _
    · rw [same]
      exact Common.rowLe_refl _
  · intro inc p member
    apply Common.rowLe_antisymm
    · exact inc p (List.mem_flatMap.mpr ⟨p,member,List.Mem.head _⟩)
    · exact inc (p.2,p.1) (List.mem_flatMap.mpr ⟨p,member,List.Mem.tail _ (List.Mem.head _)⟩)

theorem actual_union_slice_fits_appended_constraints_iff_each_side_holds542
    (a b : List UnionRowConstraint541) (m : AuthoredAssignment541) :
    ModelsActualUnionSlice541 (a ++ b) m ↔
      ModelsActualUnionSlice541 a m ∧ ModelsActualUnionSlice541 b m := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨ha,hb⟩ c hc
    exact (List.mem_append.mp hc).elim (ha c) (hb c)

def compileOriginalFullUnionFrame542 (s : State) : Option (List UnionRowConstraint541) := do
  let base ← readOriginalUnionAtoms542 (authoredNormalAtoms540 s)
  let saved ← compileFullUnionAuthoredVisible542 s.current.visible
  pure (base ++ unionPairInclusions542 saved)

theorem actual_model_projection_satisfies_every_compiled_row_union542
    {s : State} {m : Model} {cs} (read : compileOriginalFullUnionFrame542 s = some cs)
    (fit : Fits s m) : ModelsActualUnionSlice541 cs m.assignment := by
  unfold compileOriginalFullUnionFrame542 at read
  obtain ⟨base,in0,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨pairs,in1,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
  apply (actual_union_slice_fits_appended_constraints_iff_each_side_holds542 _ _ _).mpr
  refine ⟨every_original_fit_projects_to_the_exact_read_union_constraints542 in0 fit, ?_⟩
  apply (exact_union_pairs_hold_iff_both_directed_inclusions_hold542 m pairs).mp
  exact (full_union_visible_compiler_preserves_actual_same_place_agreement542 in1 m).mpr
    (an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2)

def restoreFullUnionFrameModel542 (s : State) (seed : Model) (rowModel : AuthoredAssignment541) : Model :=
  restoreOriginalAuthoredViews540 s (rowOnlyOverwrite542 seed (fun n => (rowModel n).2))

theorem restored_full_union_frame_keeps_seed_values_native_syntax_and_requested_rows542
    (s : State) (seed : Model) (rowModel : AuthoredAssignment541) :
    (∀ n, ((restoreFullUnionFrameModel542 s seed rowModel).assignment n).1 = (seed.assignment n).1) ∧
    (∀ n, ((restoreFullUnionFrameModel542 s seed rowModel).assignment n).2 = (rowModel n).2) ∧
    (restoreFullUnionFrameModel542 s seed rowModel).nativeSyntax = seed.nativeSyntax :=
  ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem any_fitting_union_assignment_lifts_to_original_full_fit_with_an_old_seed542
    {s : State} {seed : Model} {cs} (read : compileOriginalFullUnionFrame542 s = some cs)
    (oldFit : Fits s seed) {rowModel : AuthoredAssignment541}
    (allowed : ModelsActualUnionSlice541 cs rowModel) :
    Fits s (restoreFullUnionFrameModel542 s seed rowModel) := by
  unfold compileOriginalFullUnionFrame542 at read
  obtain ⟨base,in0,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨pairs,in1,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj finish
  obtain ⟨bas,vis⟩ := (actual_union_slice_fits_appended_constraints_iff_each_side_holds542 _ _ _).mp allowed
  let overwritten := rowOnlyOverwrite542 seed (fun n => (rowModel n).2)
  let restored := restoreFullUnionFrameModel542 s seed rowModel
  have rowEval (r : RowTerm Nat) :
      r.eval CommonNominalFullCarrier.model overwritten.assignment =
      r.eval CommonNominalFullCarrier.model rowModel :=
    evaluating_written_unions_uses_only_the_row_components542 overwritten.assignment rowModel (fun _ => rfl) r
  have agrees : AuthoredViewAgreement540 overwritten.assignment s.current.visible := by
    apply (full_union_visible_compiler_preserves_actual_same_place_agreement542 in1 overwritten).mp
    apply (exact_union_pairs_hold_iff_both_directed_inclusions_hold542 overwritten pairs).mpr
    intro c hc
    rw [rowEval c.1,rowEval c.2]
    exact vis c hc
  refine ⟨⟨⟨⟨?_,oldFit.1.1.1.2⟩,oldFit.1.1.2⟩,?_⟩,oldFit.2⟩
  · intro atom ha
    change atom ∈ authoredNormalAtoms540 s at ha
    rw [(reading_original_row_atoms_is_exactly_writing_them_back542 _ _).mp in0] at ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    change Common.rowLe (c.1.eval CommonNominalFullCarrier.model overwritten.assignment)
      (c.2.eval CommonNominalFullCarrier.model overwritten.assignment)
    rw [rowEval c.1,rowEval c.2]
    exact bas c hc
  · intro a h
    obtain ⟨v,found,tag,name,args⟩ :=
      canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agrees a h
    refine ⟨v, ?_, tag, name, args⟩
    change (match canonicalAuthoredViews540 overwritten.assignment s.current.visible a.place with
      | some x => some x
      | none => overwritten.authoredValues a.place) = some v
    rw [found]

def writtenRowInModel542 (m : Model) (r : RowTerm Nat) : Common.Row :=
  r.eval CommonNominalFullCarrier.model m.assignment

def queryOriginalFullUnion542 (s : State) (a b : RowTerm Nat) : Option Bool :=
  (compileOriginalFullUnionFrame542 s).map (fun cs => checkDistinctFiniteUnionSliceEntailment541 cs a b)

theorem compiled_original_row_union_entailment_is_exact_in_all_old_fits542
    {s : State} {cs : List UnionRowConstraint541}
    (comp : compileOriginalFullUnionFrame542 s = some cs) (nonempty : ∃ seed, Fits s seed)
    (a b : RowTerm Nat) :
    queryOriginalFullUnion542 s a b = some true ↔
    ∀ m, Fits s m → Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  simp only [queryOriginalFullUnion542,comp,Option.map_some,Option.some.injEq,
    deduplicated_union_checker_returns_the_same_boolean541,
    finite_union_checker_is_exact_under_all_real_assignments_of_the_pure_slice541]
  constructor
  · intro all m fit
    exact all m.assignment (actual_model_projection_satisfies_every_compiled_row_union542 comp fit)
  · rintro all assignment allowed
    obtain ⟨seed,old⟩ := nonempty
    let restored := restoreFullUnionFrameModel542 s seed assignment
    have rowEval (r : RowTerm Nat) : writtenRowInModel542 restored r =
        r.eval CommonNominalFullCarrier.model assignment :=
      evaluating_written_unions_uses_only_the_row_components542 restored.assignment assignment (fun _ => rfl) r
    rw [← rowEval a, ← rowEval b]
    exact all restored (any_fitting_union_assignment_lifts_to_original_full_fit_with_an_old_seed542 comp old allowed)

theorem a_false_compiled_source_row_query_reconstructs_a_genuine_original_counterfit542
    {s : State} {a b : RowTerm Nat} {seed : Model} (oldFit : Fits s seed)
    (no : queryOriginalFullUnion542 s a b = some false) :
    ∃ m, Fits s m ∧ ¬ Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) ∧
      (∀ n, (m.assignment n).1 = (seed.assignment n).1) ∧ m.nativeSyntax = seed.nativeSyntax := by
  obtain ⟨cs,comp,notTrue⟩ := Option.map_eq_some_iff.mp no
  have test : checkFiniteUnionSliceEntailment541 cs a b = false := by
    rw [← deduplicated_union_checker_returns_the_same_boolean541]
    exact notTrue
  obtain ⟨bits,answer⟩ := explain_failed_finite_union_query_returns_a_witness541 cs a b test
  obtain ⟨valid,fails⟩ := computed_failed_finite_union_query_gives_actual_countermodel541 cs a b bits answer
  let rows := authoredFlagProbe541 bits
  let restored := restoreFullUnionFrameModel542 s seed rows
  have perm (r : RowTerm Nat) : writtenRowInModel542 restored r = r.eval CommonNominalFullCarrier.model rows :=
    evaluating_written_unions_uses_only_the_row_components542 restored.assignment rows (fun _ => rfl) r
  refine ⟨restored,any_fitting_union_assignment_lifts_to_original_full_fit_with_an_old_seed542 comp oldFit valid,
    ?_,fun n => rfl,rfl⟩
  rw [perm a,perm b]
  exact fails

theorem an_unsupported_original_union_frame_has_no_entailment_answer542
    {s : State} (unknown : compileOriginalFullUnionFrame542 s = none) (a b : RowTerm Nat) :
    queryOriginalFullUnion542 s a b = none := by simp [queryOriginalFullUnion542,unknown]

theorem a_compiled_original_union_query_is_false_exactly_when_a_full_old_model_refutes_it542
    {s : State} {cs : List UnionRowConstraint541} {seed : Model}
    (comp : compileOriginalFullUnionFrame542 s = some cs) (old : Fits s seed) (a b : RowTerm Nat) :
    queryOriginalFullUnion542 s a b = some false ↔
    ∃ m, Fits s m ∧ ¬ Common.rowLe (writtenRowInModel542 m a) (writtenRowInModel542 m b) := by
  constructor
  · intro bad
    obtain ⟨m,fit,no,_,_⟩ := a_false_compiled_source_row_query_reconstructs_a_genuine_original_counterfit542 old bad
    exact ⟨m,fit,no⟩
  · rintro ⟨m,fit,notLe⟩
    cases bit : checkDistinctFiniteUnionSliceEntailment541 cs a b with
    | false => simp [queryOriginalFullUnion542,comp,bit]
    | true =>
      have yes : queryOriginalFullUnion542 s a b = some true := by simp [queryOriginalFullUnion542,comp,bit]
      exact False.elim (notLe ((compiled_original_row_union_entailment_is_exact_in_all_old_fits542
        comp ⟨seed,old⟩ a b).mp yes m fit))

end Yulang.G21OriginalKind535
