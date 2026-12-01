import Yulang.GeneralDeclarativeI65I74OriginalG07G08SupplyGoal563

namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (visible485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open PlainMerged416 (variantRow416)

/-- Candidate payloads are projected only from actual variable-payload
variant equations. This inventory is not an independently backed check. -/
def finitePlainPayloads564 (rows : List Equation) : List (Nat × Nat) :=
  rows.filterMap fun row =>
    match row.right with
    | .variant tag (.variable payload) => some (tag,payload)
    | _ => none

private theorem actual_plain_variant_is_listed564 (rows : List Equation) {root tag payload : Nat}
    (h : variantRow416 root tag payload ∈ rows) : (tag,payload) ∈ finitePlainPayloads564 rows :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

private theorem visible_index_of_exact_get564 {A : Type} {xs : List A} {i : Nat} {x : A}
    (h : xs[i]? = some x) : i ∈ List.range xs.length :=
  List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose

/-- Generate before any report is supplied, from original visible slots,
literal head arguments, origins, and actual equation payloads. A separate
checker discards all combinations that lack the exact ordinary authority. -/
def plainSourceCandidates564 (p : FullProblem) (s : SourceLedger502 p) : List FrozenGroupWire521 :=
  let c := p.old.state.core.current
  let os := p.old.state.core.origins
  let bound := finitePlainPayloads564 (GeneralDeclarativeWitnessOrigins350.visible s.table)
  (List.range (visible485 p).length).flatMap fun vis =>
    (rosterCell485 p vis).toList.flatMap fun seat =>
    (List.range p.old.root.demand.arguments.length).flatMap fun arg =>
    seat.2.head[arg]?.toList.flatMap fun pat =>
    (List.range os.length).flatMap fun origin =>
    os[origin]?.toList.flatMap fun row =>
    (finitePlainPayloads564 c.ordinary.equations).flatMap fun mid =>
    (readPlainTagTree517 mid.1 pat).toList.flatMap fun tree =>
    bound.flatMap fun lo =>
    bound.map fun hi =>
      let payload : Capture := ⟨lo.2,mid.2,hi.2⟩
      (.inl ⟨vis,⟨mid.1,arg,seat.1,row.issuer,writtenCopies517 tree payload⟩⟩,
        [payload.lower,payload.center,payload.upper,origin])

theorem original_plain_witness_words_appear_in_finite_source_inventory564
    {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (origin : Nat)
    (there : p.old.state.core.origins[origin]? = some j.origin) :
    (.inl r,[j.whole.lower,j.whole.center,j.whole.upper,origin]) ∈ plainSourceCandidates564 p s := by
  unfold plainSourceCandidates564
  apply List.mem_flatMap.mpr
  refine ⟨r.visible,visible_index_of_exact_get564 j.seat.1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(r.localReport.declaration,j.decl),
    Option.mem_toList.mpr ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.localReport.argument,visible_index_of_exact_get564 j.actual,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨authoredPlainTagTree517 r.localReport.tag j.written,Option.mem_toList.mpr j.headAt,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨origin,visible_index_of_exact_get564 there,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j.origin,Option.mem_toList.mpr there,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(r.localReport.tag,j.whole.center),actual_plain_variant_is_listed564 _ j.center,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j.written,Option.mem_toList.mpr
    (reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517 ..),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(r.localReport.tag,j.whole.lower),actual_plain_variant_is_listed564 _ ((s.visible _).mpr j.lower),?_⟩
  apply List.mem_map.mpr
  refine ⟨(r.localReport.tag,j.whole.upper),actual_plain_variant_is_listed564 _ ((s.visible _).mpr j.upper),?_⟩
  have whole : (⟨j.whole.lower,j.whole.center,j.whole.upper⟩ : Capture) = j.whole := by
    cases j.whole
    rfl
  have rebuilt :
      (⟨r.visible,⟨r.localReport.tag,r.localReport.argument,r.localReport.declaration,
        j.origin.issuer,writtenCopies517 j.written j.whole⟩⟩ : G08PlainReport521) = r := by
    rw [j.issuer,←j.copies]
  change ((Sum.inl (⟨r.visible,⟨r.localReport.tag,r.localReport.argument,r.localReport.declaration,
    j.origin.issuer,writtenCopies517 j.written
      ⟨j.whole.lower,j.whole.center,j.whole.upper⟩⟩⟩ : G08PlainReport521) : FrozenGroupReport521),
      [j.whole.lower,j.whole.center,j.whole.upper,origin]) = _
  rw [whole,rebuilt]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
