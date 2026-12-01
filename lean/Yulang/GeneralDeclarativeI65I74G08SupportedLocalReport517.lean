import Yulang.GeneralDeclarativeI65I74G08LocalEnvelope517

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open SourceSupport502 (SourceLedger502)
open RetainedFull445 (FullProblem)
open PlainMerged416 (variantRow416)

def requiredWholeRows517 (tag : Nat) (arg payload : Capture) (first second : Expr) :
    List Equation :=
  [variantRow416 arg.lower tag payload.lower,variantRow416 arg.center tag payload.center,
    variantRow416 arg.upper tag payload.upper,⟨payload.center,.join first second⟩]

/-- This gate concerns which source rows are available as positive
evidence. Withholding a row does not manufacture a diagnostic. -/
def checkVisibleLocalPlain517 (s : I72.State) (q : I72.Request)
    (visibleRows : List Equation) (r : LocalPlainWholeReport517)
    (w : LocalPlainWholeWitness517) : Bool :=
  match readExactPlainWhole517 s q r.tag (PlainWitnessWire517 r w) with
  | none => false
  | some a => decide (a.place.source.issuer = r.issuer ∧
      ∀ row ∈ requiredWholeRows517 r.tag a.place.arg a.place.payload a.place.first a.place.second,
        row ∈ visibleRows)

theorem supported_plain_report_is_exactly_the_independent_judgment_with_its_same_rows_visible517
    (s : I72.State) (q : I72.Request) (visibleRows : List Equation) (r : LocalPlainWholeReport517) :
    (∃ w, checkVisibleLocalPlain517 s q visibleRows r w = true) ↔
    ∃ a : OriginalPlainWholeJudgment517 s q r,
      ∀ row ∈ requiredWholeRows517 r.tag a.arg a.payload a.first a.second, row ∈ visibleRows := by
  constructor
  · rintro ⟨w,yes⟩
    cases ran : readExactPlainWhole517 s q r.tag (PlainWitnessWire517 r w) with
    | none => simp [checkVisibleLocalPlain517,ran] at yes
    | some a =>
      let x := a.place
      have check : x.source.issuer = r.issuer ∧
          ∀ row ∈ requiredWholeRows517 r.tag x.arg x.payload x.first x.second, row ∈ visibleRows := by
        simpa [checkVisibleLocalPlain517,ran,x] using yes
      let j : OriginalPlainWholeJudgment517 s q r :=
        ⟨x.arg,x.payload,x.atArgument,x.source,List.mem_of_getElem? x.atOrigin,
          x.centerOfArgument,x.originEndpoint,check.1,List.mem_of_getElem? x.lowerRow,
          List.mem_of_getElem? x.centerRow,List.mem_of_getElem? x.upperRow,x.first,x.second,
          List.mem_of_getElem? x.actualMerge,a.declared,a.atDecl,a.role,a.tree,a.actualGroup,
          a.merged,a.literalCaptures,a.safe⟩
      exact ⟨j,check.2⟩
  · rintro ⟨a,visible⟩
    obtain ⟨i,atOrigin⟩ := List.mem_iff_getElem?.mp a.actualOrigin
    obtain ⟨lo,atLo⟩ := List.mem_iff_getElem?.mp a.lower
    obtain ⟨mid,atMid⟩ := List.mem_iff_getElem?.mp a.center
    obtain ⟨hi,atHi⟩ := List.mem_iff_getElem?.mp a.upper
    obtain ⟨join,atJoin⟩ := List.mem_iff_getElem?.mp a.realJoin
    let w : LocalPlainWholeWitness517 := ⟨i,lo,mid,hi,join⟩
    let physical : PhysicalTaggedWhole517 s q (PlainWitnessWire517 r w).rows r.tag :=
      ⟨a.arg,a.payload,a.actualArgument,a.origin,atOrigin,a.atCenter,a.actualTagPayload,
        atLo,atMid,atHi,a.first,a.second,atJoin⟩
    let exact : ExactPlainWholeRead517 s q r.tag (PlainWitnessWire517 r w) :=
      ⟨physical,a.decl,a.declaration,a.role,a.tree,a.written,a.merged,a.exactCopies,a.rawSafe⟩
    refine ⟨w,?_⟩
    simp [checkVisibleLocalPlain517,
      exact_plain_group_and_actual_whole_rows_replay_at_their_original_position517 exact,
      exact,physical,a.issuer]
    exact visible

theorem a_supported_G08_local_report_uses_only_rows_in_the_independent_original_ledger_restriction517
    {p : FullProblem} (s : SourceLedger502 p) (r : LocalPlainWholeReport517) :
    (∃ w, checkVisibleLocalPlain517 p.old.state p.old.root
      (GeneralDeclarativeWitnessOrigins350.visible s.table) r w = true) ↔
    ∃ a : OriginalPlainWholeJudgment517 p.old.state p.old.root r,
      ∀ row ∈ requiredWholeRows517 r.tag a.arg a.payload a.first a.second,
        row ∈ (GeneralDeclarativeOrigins321.restriction s.backed).equations := by
  rw [supported_plain_report_is_exactly_the_independent_judgment_with_its_same_rows_visible517]
  constructor <;> rintro ⟨a,rows⟩
  · exact ⟨a,fun row member => (s.visible row).mp (rows row member)⟩
  · exact ⟨a,fun row member => (s.visible row).mpr (rows row member)⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
