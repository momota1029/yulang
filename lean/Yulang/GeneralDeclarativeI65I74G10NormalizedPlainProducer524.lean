import Yulang.GeneralDeclarativeI65I74G10NominalGroupProducer524
import Yulang.GeneralDeclarativeI65I74G10PlainWireInventory524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessOrigins350 (visible)

def originalOrdinaryPayloads524 (rows : List Equation) (root tag : Nat) : List Nat :=
  rows.filterMap fun row => (inspectTagPayload517 row root tag).map Subtype.val

theorem every_written_tag_payload_occurs_in_the_actual_ordinary_input_lane524
    (rows : List Equation) (root tag payload : Nat)
    (here : PlainMerged416.variantRow416 root tag payload ∈ rows) :
    payload ∈ originalOrdinaryPayloads524 rows root tag := by
  apply List.mem_filterMap.mpr
  exact ⟨_,here,by simp [inspectTagPayload517,PlainMerged416.variantRow416]⟩

def normalizedPlainWires524 {p : FullProblem} (s : SourceLedger502 p) (vis raw i tag : Nat)
    (tree : PlainTagTree517) (arg : Capture) : List FrozenGroupWire521 :=
  let origins := p.old.state.core.origins
  let supported := GeneralDeclarativeWitnessOrigins350.visible s.table
  let ordinary := p.old.state.core.current.ordinary.equations
  (originalOrdinaryPayloads524 supported arg.lower tag).flatMap fun lo =>
   (originalOrdinaryPayloads524 ordinary arg.center tag).flatMap fun mid =>
    (originalOrdinaryPayloads524 supported arg.upper tag).flatMap fun hi =>
     (List.range origins.length).filterMap fun origin => do
       let originRow ← origins[origin]?
       let r : LocalPlainWholeReport517 := ⟨tag,i,raw,originRow.issuer,writtenCopies517 tree ⟨lo,mid,hi⟩⟩
       pure (.inl ⟨vis,r⟩,[lo,mid,hi,origin])

/-- A normalized positive uses the independently backed lower and upper
observations and the literal center and issuer. It does not require
that normalization left a physical join row. -/
def synthesizeNormalizedPlainGroup524 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) : Option FrozenGroupWire521 := do
  let written ← f.decl.head[i]?
  let tag ← firstWrittenPlainTag524 written
  let tree ← readPlainTagTree517 tag written
  let arg ← p.old.root.demand.arguments[i]?
  (normalizedPlainWires524 s vis f.ordinal i tag tree arg).find? (checkGroupAtFrame524 s f vis i)

theorem every_generated_normalized_plain_group_replays_at_its_same_original_frame524
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) (w : FrozenGroupWire521)
    (made : synthesizeNormalizedPlainGroup524 s f vis i = some w) :
    checkGroupAtFrame524 s f vis i w = true := by
  obtain ⟨pattern,_,tail⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨tag,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨tree,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨arg,_,found⟩ := Option.bind_eq_some_iff.mp tail
  exact List.find?_some found

theorem every_independent_normalized_plain_group_has_a_computed_original_source_packet524
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i : Nat} {r : G08PlainReport521} (group : G08GroupAtFrame521 s f vis i (.inl r)) :
    (synthesizeNormalizedPlainGroup524 s f vis i).isSome = true := by
  cases group with
  | plain visAt atArg j same =>
    let tag := r.localReport.tag
    have authored : f.decl.head[i]? = some (authoredPlainTagTree517 tag j.written) := by
      rw [same.2.1,←atArg]
      exact j.headAt
    have actual : p.old.root.demand.arguments[i]? = some j.arg := atArg ▸ j.actual
    obtain ⟨idx,atOrigin⟩ := List.mem_iff_getElem?.mp j.originPresent
    let w : FrozenGroupWire521 := (.inl r,[j.whole.lower,j.whole.center,j.whole.upper,idx])
    have present : w ∈ normalizedPlainWires524 s vis f.ordinal i tag j.written j.arg := by
      simp only [normalizedPlainWires524,List.mem_flatMap,List.mem_filterMap,List.mem_range]
      refine ⟨j.whole.lower,every_written_tag_payload_occurs_in_the_actual_ordinary_input_lane524 _ _ _ _ ((s.visible _).mpr j.lower),
        j.whole.center,every_written_tag_payload_occurs_in_the_actual_ordinary_input_lane524 _ _ _ _ j.center,
        j.whole.upper,every_written_tag_payload_occurs_in_the_actual_ordinary_input_lane524 _ _ _ _ ((s.visible _).mpr j.upper),
        idx,(List.getElem?_eq_some_iff.mp atOrigin).choose,?_⟩
      have shapes : (⟨vis,⟨tag,i,f.ordinal,j.origin.issuer,writtenCopies517 j.written j.whole⟩⟩ :
          G08PlainReport521) = r := by
        rw [←visAt,←atArg,same.1,j.issuer,←j.copies]
      have folded : (⟨j.whole.lower,j.whole.center,j.whole.upper⟩ : Capture) = j.whole := by
        cases j.whole
        rfl
      simp only [atOrigin,Bind.bind,Option.bind,folded,shapes,w]
      rfl
    have check : checkGroupAtFrame524 s f vis i w = true := by
      have good : f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
          (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) = literalWholeCaptureWord517 j.whole) :=
        ⟨same.1,same.2.1,fun n bound => congrArg literalWholeCaptureWord517 (same.2.2 n bound)⟩
      have address : r.visible = vis ∧ r.localReport.argument = i := ⟨visAt,atArg⟩
      unfold checkGroupAtFrame524 w
      simp only [readFrozenGroupAtFrame521,dite_eq_left address,
        an_original_plain_judgment_replays_its_unchanged_whole_receipt_without_a_join_row521 j idx atOrigin,
        Bind.bind,Option.bind]
      change ((if h : f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
          (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) = literalWholeCaptureWord517 j.whole) then
          some (⟨⟨h.1,h.2.1,fun n b => (literal_whole_triples_distinguish_all_three_source_slots518 ..).mp
            (h.2.2 n b)⟩⟩ : PLift (G08PlainAttached521 j f))
        else none).bind fun result =>
          some (G08GroupAtFrame521.plain visAt atArg j result.down)).isSome = true
      rw [dite_eq_left good]
      rfl
    simp only [synthesizeNormalizedPlainGroup524,authored,
      the_first_authored_plain_tag_is_exact_for_every_original_plain_tree524,
      reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517,actual,
      Bind.bind,Option.bind,List.find?_isSome]
    exact ⟨w,present,check⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
