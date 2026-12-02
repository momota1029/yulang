import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootWireRead585
import Yulang.GeneralDeclarativeI65I74SurfaceExactFiniteWireFields585

/-! Close the frozen recursive source maker and checker without
caller-supplied route, trace, certificate table or body identity. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584
open S3
open RawHandoff578 (atWrittenRoot old_source_context_after_unique_written_root)

def makeRecursivePositiveWire (f : File) (q : Nat) : Option WirePacket := do
  if !decide (SyntaxScope f) then none else
  let t ← Emit574.emit f q
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let (root,_) ← p.call.rootRole
  let o ← routeWrittenSolvedRoot t
  match o.outcome with
  | .uniqueWhereFree j =>
    let rep ← positiveReportAt p st j
    pure (⟨atWrittenRoot p st root,f,q⟩,rep,readPositiveWire st o j)
  | _ => none

def checkRecursivePositiveWire (f : File) (q : Nat) (rep : SelectedReport) (w : SurfaceWire) : Bool :=
  match makeRecursivePositiveWire f q with
  | some (_,expected,exactWire) => compareFiniteWireFields rep expected w exactWire
  | none => false

theorem recursive_wire_checker_reads_all_and_only_made_fields
    (f : File) (q : Nat) (rep : SelectedReport) (w : SurfaceWire) :
    checkRecursivePositiveWire f q rep w = true ↔ ∃ packet, makeRecursivePositiveWire f q = some (packet,rep,w) := by
  unfold checkRecursivePositiveWire
  cases got : makeRecursivePositiveWire f q with
  | none => simp
  | some pair =>
    obtain ⟨packet,expected,correct⟩ := pair
    rw [finite_wire_field_compare_iff]
    simp [eq_comm]

theorem same_tape_positive_make_equation
    {f : File} {q root j : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {st : Stage} {o : Routing} {rep : SelectedReport}
    (sc : SyntaxScope f) (em : Emit574.emit f q = some t) (rt : RootRole f c root name)
    (raw : WrittenPayload f q c t p r)
    (low : Lower578.lower t = some st) (run : routeWrittenSolvedRoot t = some o)
    (pos : o.outcome = .uniqueWhereFree j) (body : positiveReportAt p st j = some rep) :
    makeRecursivePositiveWire f q = some (⟨atWrittenRoot p st root,f,q⟩,rep,readPositiveWire st o j) := by
  have ro := (raw.prefixExact.exactOccurrence.uniqueRootRole root name).mpr rt
  simp [makeRecursivePositiveWire,sc,em,raw.executablePrefix,low,ro,run,pos,body]

theorem made_recursive_positive_packet_reads_its_original_source
    {f : File} {q root : Nat} {c : Call} {rn n : String} {arg : Nat}
    {packet : Packet} {rep : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (item : c.item.value = .recCall n arg)
    (got : makeRecursivePositiveWire f q = some (packet,rep,w)) :
    ExactRecursivePositiveWire f q c root packet rep w := by
  let t := Emit574.emittedTape f q
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  have em : Emit574.emit f q = some t := rfl
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca ht item
  obtain ⟨a,s,st,_,o,run,_,low,es,_,_,_,ord,orig,fits⟩ :=
    actual_written_root_routes_exactly sc ca em rt raw
  cases pos : o.outcome with
  | reachedK2 probes =>
    simp [makeRecursivePositiveWire,sc,em,low,run,pos] at got
  | noPositiveVerdict =>
    simp [makeRecursivePositiveWire,sc,em,low,run,pos] at got
  | uniqueWhereFree j =>
    obtain ⟨st',rep',low',rp,src⟩ :=
      positive_route_has_actually_selected_the_located_body sc ca em rt raw run pos
    have equalStages : st' = st := Option.some.inj (low'.symm.trans low)
    subst st'
    have canonical := same_tape_positive_make_equation sc em rt raw low run pos rp
    obtain ⟨pEq,rest⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans canonical))
    obtain ⟨rEq,wEq⟩ := Prod.mk.inj rest
    subst packet
    subst rep
    subst w
    obtain ⟨reads,marks⟩ := the_actual_selected_receipt_reads_the_same_stage_and_root
      sc rt raw es ord orig fits pos rp
    have cx := (old_source_context_after_unique_written_root raw.prefixExact es rt).2
    exact ⟨t,p,st,o,j,em,raw.executablePrefix,low,es,run,pos,rfl,⟨rfl,rfl,cx⟩,
      src,reads,marks,rfl,rfl,rfl,rfl,rfl⟩

theorem every_independent_positive_recursive_dictionary_is_made_and_checked
    {f : File} {q root : Nat} {c : Call} {rn n : String} {arg : Nat}
    {d : CommonRoleOutermostResolver.Dictionary}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (item : c.item.value = .recCall n arg) (sel : SelectsDictionary f c d) :
    ∃ packet rep w, makeRecursivePositiveWire f q = some (packet,rep,w) ∧
      rep.dictionary = d ∧ checkRecursivePositiveWire f q rep w = true := by
  obtain ⟨t,p,st,o,rep,j,em,lp,ls,run,pos,body,ind⟩ :=
    every_positive_recursive_source_dictionary_gets_its_original_body sc ca rt item sel
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  have sameT : t = Emit574.emittedTape f q := Option.some.inj em.symm
  obtain ⟨p',r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca
    (sameT.symm ▸ ht) item
  have sameP : p' = p := Option.some.inj (raw.executablePrefix.symm.trans lp)
  subst p'
  have made := same_tape_positive_make_equation sc em rt raw ls run pos body
  exact ⟨_,_,_,made,ind.2.2.2.1,(recursive_wire_checker_reads_all_and_only_made_fields _ _ _ _).mpr ⟨_,made⟩⟩

theorem unchanged_scoped_recursive_positive_wire_goal_holds :
    ScopedRecursivePositiveWireGoal585 := by
  refine ⟨makeRecursivePositiveWire,checkRecursivePositiveWire,?_,?_,
    recursive_wire_checker_reads_all_and_only_made_fields⟩
  · intro f q root c rn n arg sc ca rt item packet rep w got
    exact made_recursive_positive_packet_reads_its_original_source sc ca rt item got
  · intro f q root c rn n arg d sc ca rt item sel
    exact every_independent_positive_recursive_dictionary_is_made_and_checked sc ca rt item sel

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
