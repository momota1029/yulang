import Yulang.GeneralDeclarativeI65I74G08WholePlainMeaning517

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativePriority321 (RootRecurs)
open PlainMerged416 (variantRow416 originX6)

structure LocalPlainWholeReport517 where
  tag : Nat
  argument : Nat
  declaration : Nat
  issuer : List Nat
  copies : List (Nat × WholeCaptureWord517)

/-- Independent local rule. Equation and origin membership are
declarative; the numeric witness will reify their physical addresses.
This is not a candidate election or a claim about resolved where bodies. -/
structure OriginalPlainWholeJudgment517 (s : I72.State) (q : I72.Request)
    (r : LocalPlainWholeReport517) where
  arg : Capture
  payload : Capture
  actualArgument : q.demand.arguments[r.argument]? = some arg
  origin : Origin
  actualOrigin : origin ∈ s.core.origins
  atCenter : origin.slot = arg.center
  actualTagPayload : origin.endpoint = originX6 r.tag payload.center
  issuer : origin.issuer = r.issuer
  lower : variantRow416 arg.lower r.tag payload.lower ∈ s.core.current.ordinary.equations
  center : variantRow416 arg.center r.tag payload.center ∈ s.core.current.ordinary.equations
  upper : variantRow416 arg.upper r.tag payload.upper ∈ s.core.current.ordinary.equations
  first : Expr
  second : Expr
  realJoin : (⟨payload.center,.join first second⟩ : Equation) ∈ s.core.current.ordinary.equations
  decl : Declaration
  declaration : (authoredRegistry s.core.current).declarations[r.declaration]? = some decl
  role : decl.role = q.demand.role
  tree : PlainTagTree517
  written : decl.head[r.argument]? = some (authoredPlainTagTree517 r.tag tree)
  merged : 2 ≤ tree.binders.length
  exactCopies : r.copies = writtenCopies517 tree payload
  rawSafe : ¬ RootRecurs s.core.current.ordinary q.demand

structure LocalPlainWholeWitness517 where
  origin : Nat
  lower : Nat
  center : Nat
  upper : Nat
  joinRow : Nat

def PlainWitnessWire517 (r : LocalPlainWholeReport517) (w : LocalPlainWholeWitness517) :
    PlainMergeReadWire517 :=
  ⟨r.declaration,⟨r.argument,w.origin,w.lower,w.center,w.upper,w.joinRow⟩,r.copies⟩

def checkLocalPlainWholeReport517 (s : I72.State) (q : I72.Request)
    (r : LocalPlainWholeReport517) (w : LocalPlainWholeWitness517) : Bool :=
  match readExactPlainWhole517 s q r.tag (PlainWitnessWire517 r w) with
  | some old => old.place.source.issuer == r.issuer
  | none => false

theorem checked_local_plain_whole_report_reflects_its_independent_same_source_judgment517
    {s q r w} (yes : checkLocalPlainWholeReport517 s q r w = true) :
    Nonempty (OriginalPlainWholeJudgment517 s q r) := by
  cases ran : readExactPlainWhole517 s q r.tag (PlainWitnessWire517 r w) with
  | none => simp [checkLocalPlainWholeReport517,ran] at yes
  | some a =>
    let x := a.place
    have issuer : x.source.issuer = r.issuer := by
      simpa [checkLocalPlainWholeReport517,ran,x] using yes
    exact ⟨⟨x.arg,x.payload,x.atArgument,x.source,List.mem_of_getElem? x.atOrigin,
      x.centerOfArgument,x.originEndpoint,issuer,List.mem_of_getElem? x.lowerRow,
      List.mem_of_getElem? x.centerRow,List.mem_of_getElem? x.upperRow,x.first,x.second,
      List.mem_of_getElem? x.actualMerge,a.declared,a.atDecl,a.role,a.tree,a.actualGroup,
      a.merged,a.literalCaptures,a.safe⟩⟩

theorem original_plain_whole_judgment_has_a_finite_witness_with_its_exact_report517
    {s q r} (a : OriginalPlainWholeJudgment517 s q r) :
    ∃ w, checkLocalPlainWholeReport517 s q r w = true := by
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
  simp [checkLocalPlainWholeReport517,
    exact_plain_group_and_actual_whole_rows_replay_at_their_original_position517 exact,
    exact,physical,a.issuer]

theorem general_plain_local_report_has_a_witness_iff_it_has_the_original_judgment517
    (s : I72.State) (q : I72.Request) (r : LocalPlainWholeReport517) :
    (∃ w, checkLocalPlainWholeReport517 s q r w = true) ↔
      Nonempty (OriginalPlainWholeJudgment517 s q r) := by
  constructor
  · rintro ⟨w,yes⟩
    exact checked_local_plain_whole_report_reflects_its_independent_same_source_judgment517 yes
  · rintro ⟨judgment⟩
    exact original_plain_whole_judgment_has_a_finite_witness_with_its_exact_report517 judgment

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
