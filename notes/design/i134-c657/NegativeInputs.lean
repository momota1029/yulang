import NegativeStatic
import NegativeCandidateLex

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657
set_option maxRecDepth 46000
set_option maxHeartbeats 16000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

def candidates : Side → List WhereCandidate654
  | .hidden => [⟨hidHead,[],mAt 0 0 true⟩]
  | .ourPub => [⟨ourHead 0 0,[],mAt 0 0 false⟩,⟨pubHead 1 49,[],mAt 1 49 false⟩]
  | .pubOur => [⟨pubHead 0 0,[],mAt 0 0 false⟩,⟨ourHead 1 49,[],mAt 1 49 false⟩]

def whereInp (s : Side) : WhereInput654 := ⟨inp s,receiver,candidates s⟩

private theorem binaryList (s : Side) :
    binaryStaticImpls (stat s).methods = childMethods s := by cases s <;> rfl

private theorem candidates_read (s : Side) :
    (childMethods s).mapM (readOneWhereCandidate (variantRoot s) roleInventory actualArgument) =
      some (candidates s) := by
  cases s <;> simp only [childMethods,List.mapM_cons,List.mapM_nil,one_hid,one_our0,
    one_pub1,one_pub0,one_our1] <;> rfl

theorem original_where_inp (s : Side) :
    originalWhereInput (files s) q (stat s) = some (whereInp s) := by
  have roles : (entryRoleBlocks (variantRoot s)).mapM (fun b => readEntryRole b.text) =
      some roleInventory := role_inventory_read
  have rc : readReceiverShape (variantRoot s) actualArgument.call.receiver =
      some receiver := receiver_read
  have cs : (childMethods s).mapM
      (readOneWhereCandidate (variantRoot s) roleInventory (inp s).argument) =
      some (candidates s) := candidates_read s
  have hd : (candidates s).map (·.head) = (inp s).loaded := by cases s <;> rfl
  have c : (stat s).call = (inp s).argument.call := rfl
  have b : (stat s).callSite = (inp s).argument.callSite := rfl
  have rc' : readReceiverShape (variantRoot s) (inp s).argument.call.receiver =
      some receiver := rc
  simp only [originalWhereInput,Option.bind_eq_bind,variant_read,exact_guarded,roles,
    Option.bind_some,binaryList,cs,hd,c,b,and_self,ite_true,rc'] <;> rfl

#print axioms original_where_inp
end C657
