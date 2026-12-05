import PureArgument
import OrdinaryPrelude

open C656OrdinaryNormalized C656ProducePacket
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C657Pure
set_option maxRecDepth 45000
set_option maxHeartbeats 95000000
set_option cbv.maxSteps 22000000
attribute [local cbv_eval] String.contains_char_eq

def stub : WrittenReleaseStub :=
  ⟨source.recursion,source.producer,(atBlock 13).origin⟩

theorem stub_read : readReleaseStub root = some stub := by
  apply (release_stub_exact _ _).mpr
  refine ⟨atBlock 14,atBlock 13,(root.core.dropLast.dropLast).reverse,
    "my a = [e::t].p ()","my b = ({n: j a}).v (x)",rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · cbv
  · cbv
  · cbv

theorem lexical_read :
    readPrelude actualArgument (prefixBeforeRelease root) = some C656OrdinaryPrelude.lexical := by
  apply (prelude_exact _ _ _).mpr
  change PreludeWritten actualArgument
    [atBlock 1,atBlock 2,atBlock 3,atBlock 4,atBlock 5,atBlock 6,atBlock 7,atBlock 8,
      atBlock 9,atBlock 10,atBlock 11,atBlock 12] C656OrdinaryPrelude.lexical
  exact .keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) .nil)))))))))))

theorem pure_prelude_and_receiver :
    ∃ p, runPrelude bundle q = some p ∧ p.source = source ∧ p.lexical = C656OrdinaryPrelude.lexical ∧
      p.projection = pick ∧
      renumberReceiver p.graph.actualItem (.record "n" (.cycle 13)) =
        shapeAtRead p.graph (.record "n" "j" "a") := by
  obtain ⟨g,r,n,solver,replay,graph,alignment⟩ := actual_solver_with_matching_receiver
  let p : PreludePacket := ⟨C656OrdinaryPrelude.lexical,source,pick,g,r,n⟩
  have receiver : readRecNames input.argument.call.receiver = some ("j","a") := rfl
  have view : (⟨C656OrdinaryPrelude.lexical.map (·.decl),stub.recurse,stub.release,
    ⟨input.argument.call.binding,"j","a",input.argument.call.method⟩⟩ : Source) = source := rfl
  have lex : readPrelude input.argument (prefixBeforeRelease root) =
    some C656OrdinaryPrelude.lexical := lexical_read
  refine ⟨p,?_,rfl,rfl,rfl,alignment⟩
  simp only [runPrelude,Option.bind_eq_bind,exact_root,Option.bind_some,guarded_read,stub_read,
    receiver,lex,view,rec_use,Bool.not_true,Bool.false_eq_true,ite_false,
    projection,solver,replay,graph,p] <;> rfl

#print axioms pure_prelude_and_receiver
end C657Pure
