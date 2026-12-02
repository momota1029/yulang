import Yulang.GeneralDeclarativeI65I74SurfaceRawVsSolvedPaths590
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoute585
import Yulang.GeneralDeclarativeI65I74SurfaceReceiverRow589

/-! The same original located source supplies the typed prefix, physical
raw packet, inferred joint valuation and downstream lexical routing.
No caller-supplied table, model proof or precomputed outcome. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes
open RootRouting584 SolvedReceiver584
open S3 S3.Runner588
open S3.RawHandoff578 (atWrittenRoot withWrittenRoot old_source_context_after_unique_written_root)
open InputCoordinates475 (rawAt)

structure ReplayedJoint (f : File) (q root : Nat) (c : Call) (p : TypedPrefix) (r : RecTyping)
    (st : Stage) (out : Routing) (packet : Packet) : Prop where
  authoredPrefix : WrittenPayload f q c (Emit574.emittedTape f q) p r
  stage : Lower578.lower (Emit574.emittedTape f q) = some st
  filePacket : surfaceRunner588.lower f q = some packet
  readPacket : SamePacket f q c packet
  packetProblem : packet.problem = atWrittenRoot p st root
  rawRows : (rawAt packet.problem).equations = p.equations
  exactRhsRow : (rawAt packet.problem).equations[1]? = some
    ⟨r.rhsSlot,.record r.fieldKey (.variable r.returnedSlot) (.primitive .emptyRecord [])⟩
  rawIntervals : (rawAt packet.problem).normal.intervals =
    originalEdges.map (fun (u,v) => ((componentOfPrefix p r).physical u,(componentOfPrefix p r).physical v))
  separate : Function.Injective (componentOfPrefix p r).physical
  receiverSeparate : ∀ n, p.call.receiverSlot ≠ (componentOfPrefix p r).physical n
  noRawReverse : (r.returnedSlot,r.rhsSlot) ∉ (rawAt packet.problem).normal.intervals
  realSolver : inferWrittenRecursiveScheme (Emit574.emittedTape f q) =
    some (componentOfPrefix p r,fromKnownCache (componentOfPrefix p r))
  joint : JointLeast (componentOfPrefix p r) (bottomInstantiation (fromKnownCache (componentOfPrefix p r))) Sum.inl
  realRoute : routeWrittenSolvedRoot (Emit574.emittedTape f q) = some out
  exactRows : ∀ x ∈ out.rows, OriginalRow f q c root p st (componentOfPrefix p r)
    (fromKnownCache (componentOfPrefix p r)) x
  fits : OutcomeFits out.outcome out.rows

theorem scoped_original_file_supplies_a_single_joint_solution_and_route
    {f : File} {q root : Nat} {name binder : String} {arg : Nat} {c : Call}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root name)
    (operand : c.item.value = .recCall binder arg) :
    ∃ p r st out packet, ReplayedJoint f q root c p r st out packet := by
  let t := Emit574.emittedTape f q
  have emit : Emit574.emit f q = some t := rfl
  have tape : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca tape operand
  obtain ⟨a,s,st,g,out,route,inf,stRun,es,_,_,_,_,rows,fits⟩ :=
    actual_written_root_routes_exactly sc ca emit rt raw
  have actual := written_source_executes_the_real_solver raw
  have matchAns := Option.some.inj (inf.symm.trans actual)
  obtain ⟨ha,hs⟩ := Prod.mk.inj matchAns
  subst a
  subst s
  obtain ⟨wr,context⟩ := old_source_context_after_unique_written_root raw.prefixExact es rt
  let packet : Packet := ⟨atWrittenRoot p st root,f,q⟩
  have fileOut : surfaceRunner588.lower f q = some packet := by
    change lowerAuthoredFile588 f q = some packet
    simp [lowerAuthoredFile588,sc,emit,raw.executablePrefix,stRun,wr,packet]
  have edges : (rawAt packet.problem).normal.intervals = p.intervals := es.originalIntervals
  have no : (r.returnedSlot,r.rhsSlot) ∉ p.intervals := by
    rw [← component_of_written_payload_preserves_all_edges raw]
    intro h
    obtain ⟨⟨u,v⟩,member,atPair⟩ := List.mem_map.mp h
    have distinct := component_of_written_payload_has_distinct_physical_nodes raw
    have eu : u = retNode := distinct (congrArg Prod.fst atPair)
    have ev : v = rhsNode := distinct (congrArg Prod.snd atPair)
    subst u
    subst v
    exact component_excludes_the_reverse_raw_rhs_edge member
  refine ⟨p,r,st,out,packet,raw,stRun,fileOut,⟨rfl,rfl,context⟩,rfl,rfl,raw.rhsEquation,
    edges.trans (component_of_written_payload_preserves_all_edges raw).symm,
    component_of_written_payload_has_distinct_physical_nodes raw,
    physical_receiver_is_not_any_payload_endpoint raw,edges.symm ▸ no,
    actual,actual_bottom_is_least_at_all_three_slots_together _,route,rows,fits⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
