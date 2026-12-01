import Yulang.GeneralDeclarativeI65I74G08PlainCatalogue564
import Yulang.GeneralDeclarativeI65I74G08NominalCatalogue564

namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open ResidualScope508 (ReadActualEvents509)
open GeneralDeclarativeWhere319 (Capture)

def checkCatalogueItem564 {p : FullProblem} (s : SourceLedger502 p) : FrozenGroupWire521 → Bool
  | (.inl r,w) => checkFinitePlain521 p s r w
  | (.inr r,w) => checkFiniteNominal521 p r w

/-- A finite original source inventory shared before frame, where input or
report. Only the original plain/nominal checkers can retain an entry. -/
def sharedFrozenCatalogue564 {p : FullProblem} (s : SourceLedger502 p) : List FrozenGroupWire521 :=
  (plainSourceCandidates564 p s ++ nominalSourceCandidates564 p).filter (checkCatalogueItem564 s)

theorem each_shared_catalogue_entry_has_original_authority564
    {p : FullProblem} (s : SourceLedger502 p) (w : FrozenGroupWire521)
    (h : w ∈ sharedFrozenCatalogue564 s) : G08CatalogueItem522 s w := by
  have checked := (List.mem_filter.mp h).2
  rcases w with ⟨sum,words⟩
  cases sum <;> exact checked

private theorem the_actual_plain_packet_replays_and_is_catalogued564
    {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis arg : Nat}
    (visAt : r.visible = vis) (argAt : r.localReport.argument = arg)
    (j : G08PlainSource521 p s r) (attached : G08PlainAttached521 j f) :
    ∃ w, (.inl r,w) ∈ sharedFrozenCatalogue564 s ∧
      (readFrozenGroupAtFrame521 s f vis arg (.inl r) w).isSome = true := by
  obtain ⟨origin,there⟩ := List.mem_iff_getElem?.mp j.originPresent
  let w := [j.whole.lower,j.whole.center,j.whole.upper,origin]
  have exact := an_original_plain_judgment_replays_its_unchanged_whole_receipt_without_a_join_row521 j origin there
  refine ⟨w,List.mem_filter.mpr ⟨List.mem_append_left _
    (original_plain_witness_words_appear_in_finite_source_inventory564 j origin there),?_⟩,?_⟩
  · change (readPlainSourceWithoutLiteralJoin521 p s r
      ⟨j.whole.lower,j.whole.center,j.whole.upper⟩ origin).isSome = true
    simp [exact]
  · simp [readFrozenGroupAtFrame521,w,visAt,argAt,exact]
    have check : f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
        (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) =
          literalWholeCaptureWord517 j.whole) :=
      ⟨attached.1,attached.2.1,fun n h => congrArg literalWholeCaptureWord517 (attached.2.2 n h)⟩
    -- Reduce the exact literal attachment test, without another body report.
    change ((dite (f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
        (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) =
          literalWholeCaptureWord517 j.whole))
        (fun _ => some (⟨attached⟩ : PLift (G08PlainAttached521 j f)))
        (fun _ => none)).bind _).isSome = true
    rw [dite_eq_left check]
    rfl

private theorem the_actual_nominal_packet_replays_and_is_catalogued564
    {p : FullProblem} {s : SourceLedger502 p} {r : G08NominalReport521}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis arg : Nat}
    (visAt : r.visible = vis) (argAt : r.argument = arg)
    (j : G08NominalSource521 p r) (attached : G08NominalAttached521 j f) :
    ∃ w, (.inr r,w) ∈ sharedFrozenCatalogue564 s ∧
      (readFrozenGroupAtFrame521 s f vis arg (.inr r) w).isSome = true := by
  let w := [j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper]
  have exact := an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521 j
  refine ⟨w,List.mem_filter.mpr ⟨List.mem_append_right _
    (original_nominal_witness_words_appear_in_finite_source_inventory564 j),?_⟩,?_⟩
  · change (readFiniteNominalSource521 p r j.firstBinder j.lastBinder
      ⟨j.whole.lower,j.whole.center,j.whole.upper⟩).isSome = true
    simp [exact]
  · simp [readFrozenGroupAtFrame521,w,visAt,argAt,exact]
    have check : f.ordinal = r.raw ∧ f.decl = j.decl ∧
        (∀ pair ∈ r.centers, (f.input pair.1).center = pair.2) :=
      ⟨attached.1,attached.2.1,fun pair h => attached.2.2 pair.1 pair.2 h⟩
    change ((dite (f.ordinal = r.raw ∧ f.decl = j.decl ∧
          (∀ pair ∈ r.centers, (f.input pair.1).center = pair.2))
        (fun _ => some (⟨attached⟩ : PLift (G08NominalAttached521 j f)))
        (fun _ => none)).bind _).isSome = true
    rw [dite_eq_left check]
    rfl

theorem every_independent_attached_group_has_a_wire_in_the_shared_catalogue564
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis arg : Nat}
    {r : FrozenGroupReport521} (one : G08GroupAtFrame521 s f vis arg r) :
    ∃ w, (r,w) ∈ sharedFrozenCatalogue564 s ∧
      (readFrozenGroupAtFrame521 s f vis arg r w).isSome = true := by
  cases one with
  | plain visAt argAt j attach => exact the_actual_plain_packet_replays_and_is_catalogued564 visAt argAt j attach
  | nominal visAt argAt j attach => exact the_actual_nominal_packet_replays_and_is_catalogued564 visAt argAt j attach

theorem each_original_argument_tape_replays_entirely_from_the_same_finite_catalogue564
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis i reports}
    (tape : OrderedFrozenGroups521 s f vis i reports) :
    ∃ wires : List FrozenGroupWire521, wires.map Prod.fst = reports ∧
      (∀ w ∈ wires, w ∈ sharedFrozenCatalogue564 s) ∧
      (readOrderedFrozenGroups521 s f vis i wires).isSome = true := by
  induction tape with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | @cons i r rs head tail ih =>
    obtain ⟨w,there,worked⟩ := every_independent_attached_group_has_a_wire_in_the_shared_catalogue564 head
    obtain ⟨ws,original,inside,rest⟩ := ih
    obtain ⟨matched,seen⟩ := Option.isSome_iff_exists.mp worked
    obtain ⟨suffix,read⟩ := Option.isSome_iff_exists.mp rest
    refine ⟨(r,w)::ws,by simp [original],?_,by simp [readOrderedFrozenGroups521,seen,read]⟩
    intro item hit
    rcases List.mem_cons.mp hit with same | later
    · exact same.symm ▸ there
    · exact inside item later

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
