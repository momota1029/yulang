import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ClaimReference618
import Std.Data.TreeMap.Lemmas

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
open Std SurfaceA2Goal594 Packet609 Batch617

private def memoVisit {α β : Type} (ref : Nat → α) (i : Nat) (claim : β)
    (read : α → β → Bool × Bool) (cache : TreeMap Nat α) :
    (Bool × Bool) × TreeMap Nat α :=
  match cache[i]? with
  | some r => (read r claim,cache)
  | none =>
    let r := ref i
    (read r claim,cache.insert i r)

private def memoGo {α β : Type} (ref : Nat → α) (key : β → Nat) (read : α → β → Bool × Bool) :
    List β → TreeMap Nat α → List (Bool × Bool) → List (Bool × Bool)
  | [],_,reverseAnswers => reverseAnswers.reverse
  | h::t,cache,reverseAnswers =>
    let (p,next) := memoVisit ref (key h) h read cache
    memoGo ref key read t next (p :: reverseAnswers)

private def memoRun {α β : Type} (ref : Nat → α) (key : β → Nat) (read : α → β → Bool × Bool)
    (claims : List β) : List (Bool × Bool) :=
  memoGo ref key read claims ∅ []

theorem memoGo_preserves_own_claim {α β : Type}
    (ref : Nat → α) (key : β → Nat) (read : α → β → Bool × Bool)
    (claims : List β) (cache : TreeMap Nat α) (out : List (Bool × Bool))
    (exactValue : ∀ i r, cache[i]? = some r → r = ref i) :
    memoGo ref key read claims cache out = out.reverse ++
      claims.map (fun h => read (ref (key h)) h) := by
  induction claims generalizing cache out with
  | nil => simp [memoGo]
  | cons h t ih =>
    cases found : cache[key h]? with
    | some stored =>
      have same := exactValue (key h) stored found
      simp only [memoGo,memoVisit,found,same]
      rw [ih _ _ exactValue]
      simp
    | none =>
      have inserted : ∀ i r, (cache.insert (key h) (ref (key h)))[i]? = some r → r = ref i := by
        intro i r is
        rw [TreeMap.getElem?_insert] at is
        by_cases e : i = key h
        · subst i
          simpa using is.symm
        · have neq : compare (key h) i ≠ .eq := fun yes => e (Nat.compare_eq_eq.mp yes).symm
          simp only [neq,ite_false] at is
          exact exactValue _ _ is
      simp only [memoGo,memoVisit,found]
      rw [ih _ _ inserted]
      simp

theorem memoRun_exact {α β : Type} (ref : Nat → α) (key : β → Nat)
    (read : α → β → Bool × Bool) (claims : List β) :
    memoRun ref key read claims = claims.map (fun h => read (ref (key h)) h) := by
  have e : ∀ i r, (∅ : TreeMap Nat α)[i]? = some r → r = ref i := by
    intro i r h
    simp at h
  simpa [memoRun] using memoGo_preserves_own_claim ref key read claims ∅ [] e


/-- The nested option is intentional: a valid map hit recording a failed
source route does not run the route again. -/
theorem memo_keeps_even_an_original_route_that_failed {α β : Type}
    (ref : Nat → Option α) (i : Nat) (claim : β)
    (read : Option α → β → Bool × Bool) (cache : TreeMap Nat (Option α))
    (failed : cache[i]? = some none) :
    memoVisit ref i claim read cache = (read none claim,cache) := by
  simp [memoVisit,failed]


theorem memo_visit_preserves_all_positions_other_than_the_addressed_call {α β : Type}
    (ref : Nat → α) (i j : Nat) (claim : β) (read : α → β → Bool × Bool)
    (cache : TreeMap Nat α) (different : j ≠ i) :
    (memoVisit ref i claim read cache).2[j]? = cache[j]? := by
  have n : compare i j ≠ .eq := fun e => different (Nat.compare_eq_eq.mp e).symm
  cases h : cache[i]? with
  | none => simp [memoVisit,h,TreeMap.getElem?_insert,n]
  | some r => simp [memoVisit,h]

theorem memo_visit_stores_the_exact_result_for_its_addressed_call {α β : Type}
    (ref : Nat → α) (i : Nat) (claim : β) (read : α → β → Bool × Bool)
    (cache : TreeMap Nat α) (exactAt : ∀ r, cache[i]? = some r → r = ref i) :
    (memoVisit ref i claim read cache).2[i]? = some (ref i) := by
  cases h : cache[i]? with
  | none => simp [memoVisit,h]
  | some r => simpa [memoVisit,h] using congrArg some (exactAt r h)
/-- The only executable certification input is still the original file
and the ordered submitted claims. References are generated on demand by
the first encounter of a physical source index. The tree stores the
reference (or recorded failure), never a verdict. -/
def checkClaimStream618 (b : ByteArray) (claims : List Proposed) : List (Bool × Bool) :=
  match buildSharedInput b with
  | none => claims.map fun _ => (false,false)
  | some x =>
    memoRun (fun q => (routeAt x q).map (makeClaimReference q)) Prod.fst
      (fun c (_,r,w) => verdictAgainstReference c r w) claims

theorem streaming_original_claims_keeps_every_reference_and_ordered_verdict
    (b : ByteArray) (claims : List Proposed) :
    checkClaimStream618 b claims = checkClaimReferences618 b claims := by
  cases h : buildSharedInput b with
  | none => simp [checkClaimStream618,checkClaimReferences618,h]
  | some x =>
    simp only [checkClaimStream618,checkClaimReferences618,h,memoRun_exact]
    apply List.map_congr_left
    intro cl mem
    rcases cl with ⟨q,r,w⟩
    have hs : q ∈ (claims.map Prod.fst).eraseDups := List.mem_eraseDups.mpr
      (List.mem_map.mpr ⟨(q,r,w),mem,rfl⟩)
    simp only [memoized_source_index_keeps_its_exact_value _ _ q hs,Option.getD_some]

theorem streaming_original_claims_match_each_single_source_check
    (b : ByteArray) (claims : List Proposed) :
    checkClaimStream618 b claims =
      (checkBatchPhysical617 b claims).zip (checkBatchLegacy617 b claims) :=
  (streaming_original_claims_keeps_every_reference_and_ordered_verdict b claims).trans
    ((using_one_reference_per_call_preserves_every_ordered_verdict b claims).trans
      (combined_claim_cache_is_exactly_the_ordered_pair_of_old_maps b claims))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
