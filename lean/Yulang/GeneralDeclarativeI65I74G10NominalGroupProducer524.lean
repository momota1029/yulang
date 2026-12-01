import Yulang.GeneralDeclarativeI65I74G08OrderedFrozenGroups521

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (Current observed)
open GeneralDeclarativeWitnessJoinedCheck357 (unaryCode)

def exactUnaryNominalGroupShape524 : Pattern → Option (Nat × Nat × Nat × Nat)
  | .variant tag (.join (.app a [.var x]) (.app b [.var y])) =>
    if a = b ∧ x ≠ y then some (tag,a,x,y) else none
  | _ => none

def authoredPayloads524 (current : Current) (place tag name : Nat) : List Nat :=
  current.visible.filterMap fun row => do
    let (p,t,k,v) ← unaryCode row
    if p = place ∧ t = tag ∧ k = name then some v else none

theorem every_original_named_view_is_enumerated_at_its_exact_physical_argument524
    {current : Current} {place tag name payload : Nat}
    (known : observed place tag name payload ∈ current.visible) :
    payload ∈ authoredPayloads524 current place tag name := by
  apply List.mem_filterMap.mpr
  exact ⟨_,known,by simp [unaryCode,observed]⟩

def nominalWires524 (p : FullProblem) (vis raw i tag name left right : Nat)
    (arg : Capture) : List FrozenGroupWire521 :=
  let c := p.old.state.core.current
  (authoredPayloads524 c arg.lower tag name).flatMap fun lo =>
    (authoredPayloads524 c arg.center tag name).flatMap fun mid =>
      (authoredPayloads524 c arg.upper tag name).map fun hi =>
        (.inr ⟨vis,raw,i,p.old.root.occurrence,tag,name,[(left,mid),(right,mid)]⟩,[left,right,lo,mid,hi])

def checkGroupAtFrame524 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) (w : FrozenGroupWire521) : Bool :=
  (readFrozenGroupAtFrame521 s f vis i w.1 w.2).isSome

/-- The normalized names are recovered from the original pattern; the
three payload positions are enumerated only from original named views.
The existing C521 recognizer checks mode, placement and equality. -/
def synthesizeNominalGroup524 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) : Option FrozenGroupWire521 := do
  let written ← f.decl.head[i]?
  let (tag,name,left,right) ← exactUnaryNominalGroupShape524 (normalize written)
  let arg ← p.old.root.demand.arguments[i]?
  (nominalWires524 p vis f.ordinal i tag name left right arg).find? (checkGroupAtFrame524 s f vis i)

theorem every_generated_nominal_group_replays_at_the_same_checked_original_frame524
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) (w : FrozenGroupWire521)
    (made : synthesizeNominalGroup524 s f vis i = some w) :
    (readFrozenGroupAtFrame521 s f vis i w.1 w.2).isSome = true := by
  obtain ⟨patt,_,tail⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨tag,name,left,right⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨arg,_,found⟩ := Option.bind_eq_some_iff.mp tail
  change checkGroupAtFrame524 s f vis i w = true
  exact List.find?_some found

theorem every_independent_covariant_nominal_group_has_a_computed_source_packet524
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i : Nat} {r : G08NominalReport521}
    (group : G08GroupAtFrame521 s f vis i (.inr r)) :
    (synthesizeNominalGroup524 s f vis i).isSome = true := by
  cases group with
  | nominal visAt atArg j same =>
    have authored : f.decl.head[i]? = some j.written := by
      have h := j.headAt
      rw [same.2.1,←atArg]
      exact h
    have actual : p.old.root.demand.arguments[i]? = some j.arg := atArg ▸ j.actual
    have code : exactUnaryNominalGroupShape524 (normalize j.written) =
        some (r.tag,r.name,j.firstBinder,j.lastBinder) := by
      simp [j.normalized,exactUnaryNominalGroupShape524,j.distinct]
    let w : FrozenGroupWire521 :=
      (.inr r,[j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper])
    have present : w ∈ nominalWires524 p vis f.ordinal i r.tag r.name j.firstBinder j.lastBinder j.arg := by
      simp only [nominalWires524,List.mem_flatMap,List.mem_map]
      refine ⟨j.whole.lower,every_original_named_view_is_enumerated_at_its_exact_physical_argument524 j.lower,
        j.whole.center,every_original_named_view_is_enumerated_at_its_exact_physical_argument524 j.center,
        j.whole.upper,every_original_named_view_is_enumerated_at_its_exact_physical_argument524 j.upper,?_⟩
      unfold w
      have raw := same.1
      have occurrence := j.request.symm
      have centers := j.copies.symm
      cases r
      simp_all
    have check : checkGroupAtFrame524 s f vis i w = true := by
      have good : f.ordinal = r.raw ∧ f.decl = j.decl ∧
          ∀ pair ∈ r.centers, (f.input pair.1).center = pair.2 :=
        ⟨same.1,same.2.1,fun pair seen => same.2.2 pair.1 pair.2 seen⟩
      have address : r.visible = vis ∧ r.argument = i := ⟨visAt,atArg⟩
      unfold checkGroupAtFrame524 w
      simp only [readFrozenGroupAtFrame521,dite_eq_left address,
        an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521 j,
        Bind.bind,Option.bind]
      change ((if h : f.ordinal = r.raw ∧ f.decl = j.decl ∧
          ∀ pair ∈ r.centers, (f.input pair.1).center = pair.2 then
          some (⟨⟨h.1,h.2.1,fun b c seen => h.2.2 (b,c) seen⟩⟩ : PLift (G08NominalAttached521 j f))
        else none).bind fun result =>
          some (G08GroupAtFrame521.nominal (s := s) visAt atArg j result.down)).isSome = true
      rw [dite_eq_left good]
      rfl

    simp only [synthesizeNominalGroup524,authored,code,actual,Bind.bind,Option.bind,List.find?_isSome]
    exact ⟨w,present,check⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
