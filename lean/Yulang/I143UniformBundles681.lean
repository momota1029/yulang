import Yulang.I143RankBoundary681
import Yulang.I143StableTagSupport681

/-! Use the same finite bounded-slot alphabet at every depth/rank of
a projected real obligation. The bound is in the number of labels
authored in the test bundle, not a bound on arbitrary inhabitants. -/
namespace Yulang.I143.C681.UniformBundles

open Common (Ty rowLe)
open CommonFinite (ProducerLeAt)
open C680.FreeAxisFamily (input)
open Yulang.I143.C679.NoFiniteProbes (tagged inner edge)
open Rectangles (T branches)
open ArgumentProjection (knownDomain branchMeet guards observeArrow)
open StableTagSupport (supported guarded_support support close close_supported)
open TagSlots (stable alphabet bounded_exact)
open AdaptiveTags (tags)

def commonBundle : List Nat → Ty
  | [] => .top
  | i :: xs => .inter (tagged i) (commonBundle xs)

theorem bundle_observe (depth : Nat) (xs : List Nat) :
    Common.observeTy depth (commonBundle xs) = TagBundles.bundle (depth != 0) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change .inter (AdaptiveTags.tagAt depth i) (Common.observeTy depth (commonBundle xs)) =
      TagBundles.bundle (depth != 0) (i :: xs)
    rw [ih,AdaptiveTags.tagAt_eq]
    cases depth <;> rfl

theorem domain_observe (depth : Nat) (xs : List Nat) :
    Common.observeTy (depth+2) (knownDomain (commonBundle xs)) =
      TagBundles.repeatedBundle (depth != 0) xs := by
  unfold knownDomain inner edge
  have h : depth+2 = (depth+1)+1 := by omega
  rw [h,observeArrow,observeArrow,bundle_observe]
  rfl

private theorem one_branch_stable (U : Ty) (S : List Nat) (valid : supported U S)
    (i j : Nat) (notI : i ∉ S) (notJ : j ∉ S) (xs : List Nat)
    (depth rank : Nat) (C : List T) (found : C ∈ branches (Common.observeTy (depth+1) U)) :
    ProducerLeAt rowLe rank (branchMeet C)
      (Common.observeTy depth (knownDomain (commonBundle (xs.map (AdaptiveTags.swap i j))))) ↔
      ProducerLeAt rowLe rank (branchMeet C) (Common.observeTy depth (knownDomain (commonBundle xs))) := by
  by_cases first : depth < 2
  · rw [RankBoundary.shallow depth first (commonBundle (xs.map (AdaptiveTags.swap i j))) (commonBundle xs)]
  · have eq : depth = (depth-2)+2 := by omega
    rw [show Common.observeTy depth (knownDomain (commonBundle (xs.map (AdaptiveTags.swap i j)))) =
      Common.observeTy ((depth-2)+2) (knownDomain (commonBundle (xs.map (AdaptiveTags.swap i j)))) by rw [← eq],
      show Common.observeTy depth (knownDomain (commonBundle xs)) =
      Common.observeTy ((depth-2)+2) (knownDomain (commonBundle xs)) by rw [← eq],
      domain_observe,domain_observe]
    let Q := branchMeet C
    have inSupport : tags Q ⊆ S := guarded_support U S valid (depth+1) C found
    exact TagBundles.target_stable Q (TagBundles.repeatedBundle ((depth-2) != 0)) rank
      (TagBundles.repeatedBundle_commutes _) i j (fun m => notI (inSupport m)) (fun m => notJ (inSupport m)) xs

theorem guard_stable (U : Ty) (S : List Nat) (valid : supported U S) :
    stable S (fun xs => guards U (knownDomain (commonBundle xs))) := by
  intro i j ni nj xs
  constructor
  · intro all d r C found
    exact (one_branch_stable U S valid i j ni nj xs d r C found).mp (all d r C found)
  · intro all d r C found
    exact (one_branch_stable U S valid i j ni nj xs d r C found).mpr (all d r C found)

theorem uniform_finite_test (U : Ty) (S : List Nat) (valid : supported U S) (k : Nat) :
    (∀ xs, xs.length ≤ k → guards U (knownDomain (commonBundle xs))) ↔
      (∀ xs, xs.length ≤ k → alphabet S k xs → guards U (knownDomain (commonBundle xs))) :=
  bounded_exact S k _ (guard_stable U S valid)

theorem closed_block_test (body : CommonSyntax.Graph Common.Row (Fin n)) (root : Fin n) (k : Nat) :
    (∀ xs, xs.length ≤ k → guards (close body root) (knownDomain (commonBundle xs))) ↔
      (∀ xs, xs.length ≤ k → alphabet (support body) k xs →
        guards (close body root) (knownDomain (commonBundle xs))) :=
  uniform_finite_test _ _ (close_supported body root) k

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

/-- The detected failure is a real source-typing refutation. Passing
the bounded family does not prove that the input has that result. -/
theorem one_failed_bundle_refutes (key : Nat) (out : Computation) (xs : List Nat)
    (detected : ¬ guards out.1 (knownDomain (commonBundle xs))) :
    ¬ Declarative (input key 0 1) out :=
  fun h => detected (((ArgumentProjection.real_condition key out).mp h).2 (commonBundle xs))

end Yulang.I143.C681.UniformBundles
