import Yulang.GeneralDeclarativeI65I74G07LegacyClosedBoundary510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open ClosedResidual415 (ClosedRows wholeOriginal wholeExpr residualExpr strRow isSplit415)
open OpenTail414 (openRow intRow)

abbrev ClosedMetadata511 := Nat × Nat × Nat × Nat

def decodeOriginalClosedOrigin511 : CommonRecursiveNominalIntervals.Endpoint Nat → Option ClosedMetadata511
  | .ordinary (.record x (.var i) (.record y (.var j) .emptyRecord)) => some (x,i,y,j)
  | _ => none

theorem original_closed_origin_decode_exactly_its_two_written_fields511
    (e : CommonRecursiveNominalIntervals.Endpoint Nat) (bits : ClosedMetadata511) :
    decodeOriginalClosedOrigin511 e = some bits ↔ e = wholeOriginal bits.1 bits.2.1 bits.2.2.1 bits.2.2.2 := by
  obtain ⟨x,i,y,j⟩ := bits
  constructor
  · intro yes
    unfold decodeOriginalClosedOrigin511 at yes
    split at yes
    · cases Option.some.inj yes
      rfl
    · contradiction
  · intro eq
    cases eq
    rfl

def decodeClosedSplit511 (e : Equation) : Option Nat :=
  match e.right with
  | .record _ (.variable _) (.variable residual) => some residual
  | _ => none

theorem the_literal_row_split_returns_the_actual_remaining_name511 (root x i n : Nat) :
    decodeClosedSplit511 (openRow root x i n) = some n := rfl

structure ClosedCandidateBits511 (p : Checker408.Problem) where
  root : Nat
  cols : ClosedMetadata511
  residual : Nat
  o : Origin
  outputless : p.root.demand.outputs = []
  request : p.root.demand.arguments = [point root]
  origin : p.state.core.origins.filter (fun src => src.slot == root) = [o]
  decoded : decodeOriginalClosedOrigin511 o.endpoint = some cols
  split : p.state.core.current.ordinary.equations.filter (isSplit415 root cols.1 cols.2.1) =
    [openRow root cols.1 cols.2.1 residual]

local instance : DecidableEq GeneralDeclarativeWhere319.Capture
  | ⟨a,b,c⟩,⟨d,e,f⟩ => decidable_of_iff (a=d ∧ b=e ∧ c=f)
      (by simp [GeneralDeclarativeWhere319.Capture.mk.injEq])

def readClosedBits511 (p : Checker408.Problem) : Option (ClosedCandidateBits511 p) := do
  let arg ← p.root.demand.arguments.head?
  let root := arg.lower
  if request : p.root.demand.arguments = [point root] then
    if outputs : p.root.demand.outputs = [] then
      let os := p.state.core.origins.filter fun a => a.slot == root
      match atOrigin : os with
      | [o] =>
        match atValues : decodeOriginalClosedOrigin511 o.endpoint with
        | some cols =>
          let rs := p.state.core.current.ordinary.equations.filter (isSplit415 root cols.1 cols.2.1)
          match atSplit : rs with
          | [split] => do
            let rest ← decodeClosedSplit511 split
            if exactRow : split = openRow root cols.1 cols.2.1 rest then
              some ⟨root,cols,rest,o,outputs,request,atOrigin,atValues,atSplit.trans (congrArg (fun e => [e]) exactRow)⟩
            else none
          | _ => none
        | none => none
      | _ => none
    else none
  else none

/-- A certificate about concrete persisted rows only, not selection. -/
def verifyClosedBits511 {p : Checker408.Problem} (data : ClosedCandidateBits511 p) :
    Option (ClosedRows p.state p.root) :=
  let rs := p.state.core.current.ordinary.equations
  let x := data.cols.1
  let i := data.cols.2.1
  let y := data.cols.2.2.1
  let j := data.cols.2.2.2
  let n := data.residual
  let root := data.root
  if yes : x ≠ y ∧ ([root,i,j,n] : List Nat).Nodup ∧
      (⟨root,wholeExpr x i y j⟩ : Equation) ∈ rs ∧ intRow i ∈ rs ∧ strRow j ∈ rs ∧
      (⟨n,residualExpr y j⟩ : Equation) ∈ rs then
    have fromOrigin := List.mem_filter.mp (data.origin.symm ▸ List.mem_cons_self)
    have fromSplit := (List.mem_filter.mp (data.split.symm ▸ List.mem_cons_self)).1
    some ⟨root,x,i,y,j,n,data.o,fromOrigin.1,beq_iff_eq.mp fromOrigin.2,
      by rw [data.origin]; rfl,
      (original_closed_origin_decode_exactly_its_two_written_fields511 ..).mp data.decoded,
      data.request,data.outputless,yes.1,yes.2.1,yes.2.2.1,yes.2.2.2.1,
      yes.2.2.2.2.1,yes.2.2.2.2.2,fromSplit,data.split⟩
  else none

def discoverClosedRows511 (p : Checker408.Problem) : Option (ClosedRows p.state p.root) :=
  (readClosedBits511 p).bind verifyClosedBits511

theorem automatic_legacy_rows_keep_exact_original_capture_and_split511
    (p : Checker408.Problem) (actual : ClosedRows p.state p.root)
    (success : discoverClosedRows511 p = some actual) :
    ∃ read : ClosedCandidateBits511 p, readClosedBits511 p = some read ∧
      verifyClosedBits511 read = some actual ∧
      p.root.demand.arguments = [point actual.root] ∧
      p.state.core.current.ordinary.equations.filter (isSplit415 actual.root actual.x actual.intSlot) =
        [openRow actual.root actual.x actual.intSlot actual.residual] := by
  obtain ⟨r,found,checked⟩ := Option.bind_eq_some_iff.mp success
  exact ⟨r,found,checked,actual.requested,actual.uniqueSplit⟩

private theorem old_unique_original_origin_is_the_only_physical_row511
    {s : I72.State} {q : I72.Request} (a : ClosedRows s q) :
    s.core.origins.filter (fun src => src.slot == a.root) = [a.original] := by
  obtain ⟨u,atU⟩ := List.length_eq_one_iff.mp a.originalCount
  have member : a.original ∈ s.core.origins.filter (fun src => src.slot == a.root) :=
    List.mem_filter.mpr ⟨a.actualOriginal,by simp [a.originalRoot]⟩
  rw [atU] at member
  rw [List.mem_singleton.mp member]
  exact atU

def bitsOfOldRows511 (p : Checker408.Problem) (a : ClosedRows p.state p.root) : ClosedCandidateBits511 p :=
  ⟨a.root,(a.x,a.intSlot,a.y,a.strSlot),a.residual,a.original,a.noOutputs,a.requested,
   old_unique_original_origin_is_the_only_physical_row511 a,
   (original_closed_origin_decode_exactly_its_two_written_fields511 ..).mpr a.source,a.uniqueSplit⟩

theorem old_concrete_closed_rows_are_executable_without_the_old_wire_indices511
    (p : Checker408.Problem) (a : ClosedRows p.state p.root) :
    discoverClosedRows511 p = some a := by
  let b := bitsOfOldRows511 p a
  have uniq := old_unique_original_origin_is_the_only_physical_row511 a
  have found : decodeOriginalClosedOrigin511 a.original.endpoint = some (a.x,a.intSlot,a.y,a.strSlot) :=
    (original_closed_origin_decode_exactly_its_two_written_fields511 ..).mpr a.source
  have assembled : readClosedBits511 p = some b := by
    simp [readClosedBits511,a.requested,point,a.noOutputs]
    split
    next o orig =>
      have same := (List.cons.inj (orig.symm.trans uniq)).1
      subst o
      split
      next cols atCols =>
        have same := Option.some.inj (atCols.symm.trans found)
        subst cols
        split
        next row atRow =>
          have same := (List.cons.inj (atRow.symm.trans a.uniqueSplit)).1
          subst row
          simp [the_literal_row_split_returns_the_actual_remaining_name511,b,bitsOfOldRows511]
        next other =>
          exact False.elim (other _ a.uniqueSplit)
      next missing =>
        rw [found] at missing
        contradiction
    next other =>
      exact False.elim (other _ uniq)
  unfold discoverClosedRows511
  rw [assembled]
  dsimp only [Option.bind]
  have fields : verifyClosedBits511 b = some a := by
    unfold verifyClosedBits511
    dsimp only [b,bitsOfOldRows511]
    have allowed : a.x ≠ a.y ∧ ([a.root,a.intSlot,a.strSlot,a.residual] : List Nat).Nodup ∧
        (⟨a.root,wholeExpr a.x a.intSlot a.y a.strSlot⟩ : Equation) ∈ p.state.core.current.ordinary.equations ∧
        intRow a.intSlot ∈ p.state.core.current.ordinary.equations ∧
        strRow a.strSlot ∈ p.state.core.current.ordinary.equations ∧
        (⟨a.residual,residualExpr a.y a.strSlot⟩ : Equation) ∈ p.state.core.current.ordinary.equations :=
      ⟨a.different,a.distinctSlots,a.whole,a.integer,a.string,a.retainedResidual⟩
    rw [dite_eq_left allowed]
  exact fields

theorem source_only_closed_row_discovery_is_exact_legacy_rows511 (p : Checker408.Problem) :
    (discoverClosedRows511 p).isSome = true ↔ Nonempty (ClosedRows p.state p.root) := by
  constructor
  · intro yes
    obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨a⟩
  · rintro ⟨a⟩
    simp [old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p a]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
