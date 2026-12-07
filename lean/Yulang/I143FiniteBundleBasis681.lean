import Yulang.I143UnboundedBundles681
import Yulang.I143UniformBundles681

/-! Uniform exact finite basis for the homogeneous tag-bundle
subfamily. A context is not bounded in depth, rank, or role-list size.
The tested type a is still restricted to the tag-bundle fragment. -/
namespace Yulang.I143.C681.FiniteBundleBasis

open Common (Row Ty rowLe)
open CommonFinite (ProducerLe ProducerEq ProducerLeAt producerLeAt_iff_probe)
open Rectangles (T branches)
open AdaptiveTags (tags next)
open FreshBit (representative extra)
open TagBundles (bundle repeatedBundle)
open StableTagSupport (supported support close close_supported)
open ArgumentProjection (guards knownDomain branchMeet)
open UniformBundles (commonBundle domain_observe)

private theorem bundle_order (a b : List Nat) (rich : Bool) (same : ∀ j, j ∈ a ↔ j ∈ b) :
    ProducerLe rowLe (bundle rich a) (bundle rich b) := by
  intro rank
  apply (producerLeAt_iff_probe rank _ _).mpr
  intro env o seen
  apply (FreshBit.bundle_probe _ rich rank env o).mpr
  rcases (FreshBit.bundle_probe _ rich rank env o).mp seen with triv | ⟨i,found,h⟩
  · exact Or.inl triv
  · exact Or.inr ⟨i,(same i).mpr found,h⟩

theorem repeat_members (Q : T) (rich : Bool) (rank : Nat) (a b : List Nat)
    (same : ∀ i, i ∈ a ↔ i ∈ b) :
    ProducerLeAt rowLe rank Q (repeatedBundle rich a) ↔
      ProducerLeAt rowLe rank Q (repeatedBundle rich b) := by
  have basic : ProducerEq rowLe (bundle rich a) (bundle rich b) :=
    ⟨bundle_order a b rich same,bundle_order b a rich (fun j => (same j).symm)⟩
  have ab : ProducerEq rowLe (UnboundedBundles.inArrow rich a) (UnboundedBundles.inArrow rich b) :=
    CommonFinite.producerEq_arrow (leRow := rowLe) Common.rowLe_refl Common.rowLe_trans Common.rowEmpty Common.rowEmpty basic basic
  have outer : ProducerEq rowLe (repeatedBundle rich a) (repeatedBundle rich b) :=
    CommonFinite.producerEq_arrow (leRow := rowLe) Common.rowLe_refl Common.rowLe_trans Common.rowEmpty Common.rowEmpty ab
      ⟨CommonFinite.producerLe_refl _ ,CommonFinite.producerLe_refl _⟩
  rw [producerLeAt_iff_probe,producerLeAt_iff_probe]
  constructor
  · intro left e o seen
    exact left e o ((producerLeAt_iff_probe rank _ _).mp (outer.1 rank) e o seen)
  · intro right e o seen
    exact right e o ((producerLeAt_iff_probe rank _ _).mp (outer.2 rank) e o seen)

def canonical (S xs : List Nat) : List Nat :=
  S.filter (fun i => decide (i ∈ xs)) ++ extra S xs

theorem canonical_mem (S xs : List Nat) (i : Nat) :
    i ∈ canonical S xs ↔ i ∈ representative S xs := by
  simp [canonical,FreshBit.mem_representative,FreshBit.mem_extra,and_comm]

theorem compare_canonical (Q : T) (S xs : List Nat) (rich : Bool) (rank : Nat)
    (held : tags Q ⊆ S) :
    ProducerLeAt rowLe rank Q (repeatedBundle rich xs) ↔
      ProducerLeAt rowLe rank Q (repeatedBundle rich (canonical S xs)) :=
  (UnboundedBundles.bounded_by_support Q S xs rich rank held).trans
    (repeat_members Q rich rank _ _ (fun i => (canonical_mem S xs i).symm))

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: tail => subsets tail ++ (subsets tail).map (a :: ·)

theorem filter_mem_subsets (S : List Nat) (p : Nat → Bool) :
    S.filter p ∈ subsets S := by
  induction S with
  | nil => simp [subsets]
  | cons a tail ih =>
    simp only [List.filter_cons,subsets]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

def basis (S : List Nat) : List (List Nat) :=
  subsets S ++ (subsets S).map (fun xs => xs ++ [next S])

theorem canonical_mem_basis (S xs : List Nat) : canonical S xs ∈ basis S := by
  let A := S.filter (fun i => decide (i ∈ xs))
  have known : A ∈ subsets S := filter_mem_subsets S _
  change A ++ extra S xs ∈ basis S
  unfold extra
  split
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨A,known,rfl⟩)
  · simpa only [basis,List.append_nil] using List.mem_append_left ((subsets S).map _) known

theorem subsets_count (S : List Nat) : (subsets S).length = 2^S.length := by
  induction S with
  | nil => rfl
  | cons a tail ih =>
    simp only [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem basis_count (S : List Nat) : (basis S).length = 2^(S.length+1) := by
  simp only [basis,List.length_append,List.length_map,subsets_count,Nat.pow_succ]
  omega

theorem rank_basis (Q : T) (S : List Nat) (rich : Bool) (rank : Nat) (held : tags Q ⊆ S) :
    (∀ xs, ProducerLeAt rowLe rank Q (repeatedBundle rich xs)) ↔
      (∀ xs ∈ basis S, ProducerLeAt rowLe rank Q (repeatedBundle rich xs)) := by
  constructor
  · exact fun all xs _ => all xs
  · intro finite xs
    exact (compare_canonical Q S xs rich rank held).mpr
      (finite _ (canonical_mem_basis S xs))

theorem guard_canonical (U : Ty) (S : List Nat) (valid : supported U S) (xs : List Nat) :
    guards U (knownDomain (commonBundle xs)) ↔
      guards U (knownDomain (commonBundle (canonical S xs))) := by
  have one (d rank : Nat) (C : List T) (found : C ∈ branches (Common.observeTy (d+1) U)) :
      ProducerLeAt rowLe rank (branchMeet C) (Common.observeTy d (knownDomain (commonBundle xs))) ↔
        ProducerLeAt rowLe rank (branchMeet C) (Common.observeTy d (knownDomain (commonBundle (canonical S xs)))) := by
    by_cases small : d < 2
    · rw [RankBoundary.shallow d small (commonBundle xs) (commonBundle (canonical S xs))]
    · have depth : d = (d-2)+2 := by omega
      have source :
          Common.observeTy d (knownDomain (commonBundle xs)) =
            repeatedBundle ((d-2) != 0) xs := by
        simpa only [← depth] using domain_observe (d-2) xs
      have dest :
          Common.observeTy d (knownDomain (commonBundle (canonical S xs))) =
            repeatedBundle ((d-2) != 0) (canonical S xs) := by
        simpa only [← depth] using domain_observe (d-2) (canonical S xs)
      rw [source,dest]
      exact compare_canonical _ S xs _ rank (StableTagSupport.guarded_support U S valid (d+1) C found)
  exact ⟨fun all d r C found => (one d r C found).mp (all d r C found),
    fun all d r C found => (one d r C found).mpr (all d r C found)⟩

theorem uniform_basis (U : Ty) (S : List Nat) (valid : supported U S) :
    (∀ xs, guards U (knownDomain (commonBundle xs))) ↔
      (∀ xs ∈ basis S, guards U (knownDomain (commonBundle xs))) := by
  constructor
  · exact fun all xs _ => all xs
  · intro finite xs
    exact (guard_canonical U S valid xs).mpr (finite _ (canonical_mem_basis S xs))

theorem closed_block_basis (body : CommonSyntax.Graph Row (Fin n)) (root : Fin n) :
    (∀ xs, guards (close body root) (knownDomain (commonBundle xs))) ↔
      (∀ xs ∈ basis (support body), guards (close body root) (knownDomain (commonBundle xs))) :=
  uniform_basis _ _ (close_supported body root)

end Yulang.I143.C681.FiniteBundleBasis
