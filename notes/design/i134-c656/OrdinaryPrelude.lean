import OrdinaryLoader
import OrdinaryArgument
import OrdinaryNormalized

open C656OrdinaryData C656OrdinaryLoader C656OrdinaryArgument C656OrdinaryNormalized
open C656ProducePacket
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C656OrdinaryPrelude
set_option maxRecDepth 41000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 22000000
attribute [local cbv_eval] String.contains_char_eq

def stub : WrittenReleaseStub :=
  ⟨source.recursion,source.producer,(blockAt 13).origin⟩

def lexical : List KeptDecl :=
  [⟨blockAt 1,d0⟩,⟨blockAt 2,d1⟩,⟨blockAt 3,d2⟩,⟨blockAt 4,d3⟩,
   ⟨blockAt 5,d4⟩,⟨blockAt 6,d5⟩,⟨blockAt 7,d6⟩]

theorem guarded_read : guardedInput bundle q = some input := by
  simp only [guardedInput,readInput,Option.bind_eq_bind,exact_root,Option.bind_some,exact_argument,loaded_exact,
    input] <;> rfl

theorem only_loaded_child_is_visible : input.visible = [actualHead] := by cbv

theorem stub_read : readReleaseStub root = some stub := by
  apply (release_stub_exact _ _).mpr
  refine ⟨blockAt 14,blockAt 13,(root.core.dropLast.dropLast).reverse,
    "my a = [e::t].p ()","my b = ({n: j a}).v (x)",rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · cbv
  · cbv
  · cbv

theorem lexical_read : readPrelude actualArgument (prefixBeforeRelease root) = some lexical := by
  apply (prelude_exact _ _ _).mpr
  change PreludeWritten actualArgument
    [blockAt 1,blockAt 2,blockAt 3,blockAt 4,blockAt 5,blockAt 6,blockAt 7,blockAt 8,
      blockAt 9,blockAt 10,blockAt 11,blockAt 12] lexical
  exact .keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.keep (by cbv) (by cbv) rfl
    (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) (.skip (by cbv) .nil)))))))))))

theorem actual_prelude_and_receiver656 :
    ∃ p, runPrelude bundle q = some p ∧ p.source = source ∧ p.lexical = lexical ∧
      p.projection = pick ∧
      renumberReceiver p.graph.actualItem (.record "n" (.cycle 13)) =
        shapeAtRead p.graph (.record "n" "j" "a") := by
  obtain ⟨g,r,n,solver,replay,graph,alignment⟩ := actual_solver_with_matching_receiver
  let p : PreludePacket := ⟨lexical,source,pick,g,r,n⟩
  have receiver : readRecNames input.argument.call.receiver = some ("j","a") := rfl
  have view : (⟨lexical.map (·.decl),stub.recurse,stub.release,
    ⟨input.argument.call.binding,"j","a",input.argument.call.method⟩⟩ : Source) = source := rfl
  have lex : readPrelude input.argument (prefixBeforeRelease root) = some lexical := lexical_read
  refine ⟨p,?_,rfl,rfl,rfl,alignment⟩
  simp only [runPrelude,Option.bind_eq_bind,exact_root,Option.bind_some,guarded_read,stub_read,
    receiver,lex,view,rec_use,Bool.not_true,Bool.false_eq_true,ite_false,
    projection,solver,replay,graph,p] <;> rfl

theorem actual_prelude656 :
    ∃ p, runPrelude bundle q = some p ∧ p.source = source ∧ p.lexical = lexical ∧
      p.projection = pick := by
  obtain ⟨p,read,src,lex,proj,_⟩ := actual_prelude_and_receiver656
  exact ⟨p,read,src,lex,proj⟩

theorem original_full_ordinary_prelude656 :
    ∃ (p : PreludePacket) (t : ReleaseTokens654),
      PreludeOriginWritten bundle q p ∧ p.source = source ∧ p.projection = pick ∧
      readReleaseTokens bundle p = some t ∧ ReleaseTokensWritten bundle p t := by
  obtain ⟨p,success,src,_,projection⟩ := actual_prelude656
  have earlier := (original_prelude_exact _ _ _).mp success
  obtain ⟨t,rd,w⟩ := original_release_tokens_total earlier
  exact ⟨p,t,earlier,src,projection,rd,w⟩

#print axioms guarded_read
#print axioms actual_prelude656
#print axioms original_full_ordinary_prelude656

end C656OrdinaryPrelude
