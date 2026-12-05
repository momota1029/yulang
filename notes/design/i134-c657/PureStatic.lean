import PureStaticNames
import PureStaticRoster

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C657Pure
set_option maxRecDepth 41000
set_option maxHeartbeats 85000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

def stat : OriginalStatic654 :=
  ⟨C656OrdinaryArgument.writtenCall,callBlock.origin,C656OrdinaryStatic.methods,[]⟩

private theorem static_known {files : List OriginalFile} {q : OriginalOccurrence}
    {e : ReadEntry} {b : Block} {call : RowCall} {m : LoadedMethods} {faults : List MethodFault}
    (entry : readEntry files q.path = some e)
    (block : checkedCallBlock e q = some b)
    (rc : readCall b.text = some call)
    (methods : readOriginalMethods e = some m)
    (tokens : m.tokens.all (checksName files) = true)
    (ds : methodFaults m = some faults) :
    readOriginalStatic files q = some ⟨call,b.origin,m,faults⟩ := by
  simp only [readOriginalStatic,Option.bind_eq_bind,Option.bind_some,entry,block,rc,
    methods,tokens,ds,ite_true] <;> rfl

theorem pure_static : readOriginalStatic bundle q = some stat :=
  static_known exact_root ((call_block_exact _ _ _).mpr call_located)
    C656OrdinaryArgument.call_decoded pure_methods pure_names C656OrdinaryStatic.no_faults

#print axioms pure_static
end C657Pure
