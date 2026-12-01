import Yulang.GeneralDeclarativeI65I74OriginalG07G08SupplyGoal563

namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal observed)
open GeneralDeclarationPatterns (Pattern normalize)

/-- The already-approved written shape, with its actual branch order. The
checked catalogue will validate covariance, distinctness and source rows. -/
def writtenNominalGroup564 : Pattern → Option (Nat × Nat × Nat × Nat)
  | .variant tag (.join (.app name [.var left]) (.app other [.var right])) =>
      if name = other then some (tag,name,left,right) else none
  | _ => none

def actualNominalPayloads564 (rows : List AuthoredNominal) : List Nat :=
  rows.filterMap fun row =>
    match row.arguments with
    | [.value (.var payload)] => some payload
    | _ => none

private theorem actual_nominal_payload_is_listed564 (rows : List AuthoredNominal)
    {root tag name payload : Nat} (h : observed root tag name payload ∈ rows) :
    payload ∈ actualNominalPayloads564 rows :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

private theorem nominal_index_of_exact_get564 {A : Type} {xs : List A} {i : Nat} {x : A}
    (h : xs[i]? = some x) : i ∈ List.range xs.length :=
  List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose

/-- Only original declarations, argument positions and nominal observation
payloads are enumerated. No query, report, frame or output is supplied. -/
def nominalSourceCandidates564 (p : FullProblem) : List FrozenGroupWire521 :=
  let payloads := actualNominalPayloads564 p.old.state.core.current.visible
  (List.range (visible485 p).length).flatMap fun vis =>
    (rosterCell485 p vis).toList.flatMap fun seat =>
    (List.range p.old.root.demand.arguments.length).flatMap fun arg =>
    seat.2.head[arg]?.toList.flatMap fun pat =>
    (writtenNominalGroup564 (normalize pat)).toList.flatMap fun (tag,name,left,right) =>
    payloads.flatMap fun lo =>
    payloads.flatMap fun mid =>
    payloads.map fun hi =>
      (.inr ⟨vis,seat.1,arg,p.old.root.occurrence,tag,name,[(left,mid),(right,mid)]⟩,
        [left,right,lo,mid,hi])

theorem original_nominal_witness_words_appear_in_finite_source_inventory564
    {p : FullProblem} {r : G08NominalReport521} (j : G08NominalSource521 p r) :
    (.inr r,[j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper]) ∈
      nominalSourceCandidates564 p := by
  unfold nominalSourceCandidates564
  apply List.mem_flatMap.mpr
  refine ⟨r.visible,nominal_index_of_exact_get564 j.seat.1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(r.raw,j.decl),
    Option.mem_toList.mpr ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.argument,nominal_index_of_exact_get564 j.actual,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j.written,Option.mem_toList.mpr j.headAt,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(r.tag,r.name,j.firstBinder,j.lastBinder),Option.mem_toList.mpr ?_,?_⟩
  · rw [j.normalized]
    simp [writtenNominalGroup564]
  apply List.mem_flatMap.mpr
  refine ⟨j.whole.lower,actual_nominal_payload_is_listed564 _ j.lower,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j.whole.center,actual_nominal_payload_is_listed564 _ j.center,?_⟩
  apply List.mem_map.mpr
  refine ⟨j.whole.upper,actual_nominal_payload_is_listed564 _ j.upper,?_⟩
  have rebuilt :
      (⟨r.visible,r.raw,r.argument,p.old.root.occurrence,r.tag,r.name,
        [(j.firstBinder,j.whole.center),(j.lastBinder,j.whole.center)]⟩ : G08NominalReport521) = r := by
    rw [←j.request,←j.copies]
  change ((Sum.inr (⟨r.visible,r.raw,r.argument,p.old.root.occurrence,r.tag,r.name,
    [(j.firstBinder,j.whole.center),(j.lastBinder,j.whole.center)]⟩ : G08NominalReport521) :
      FrozenGroupReport521),
    [j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper]) = _
  rw [rebuilt]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
