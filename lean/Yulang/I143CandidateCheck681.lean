import Yulang.I143FreshUniversal681
import Yulang.I143UniformBundles681

/-! Exact candidate checking without quantification over all types a.
For arbitrary U the fresh label may be selected separately in each
finite branch. With uniform support there is one actual type to
substitute. The theorem does not synthesize an upper or an alternative. -/
namespace Yulang.I143.C681.CandidateCheck

open Common (Ty rowLe Subtype arrow)
open CommonFinite (ProducerLeAt)
open Rectangles (T branches)
open AdaptiveTags (tags next next_fresh tagAt tagAt_eq)
open FreshUniversal (domain exact_test)
open ArgumentProjection (knownDomain branchMeet guards observeArrow outer_exact)
open StableTagSupport (supported support close close_supported guarded_support)
open C680.FreeAxisFamily (input unitTy row)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I143.C679.NoFiniteProbes (tagged inner edge)

theorem domain_observe (depth : Nat) (a : Ty) :
    Common.observeTy (depth+2) (knownDomain a) = domain (Common.observeTy depth a) := by
  unfold knownDomain inner edge domain FreshUniversal.self
  have de : depth+2 = (depth+1)+1 := by omega
  rw [de,observeArrow,observeArrow]
  rfl

theorem chosen_tag (depth i : Nat) :
    Common.observeTy depth (tagged i) = FreshBit.atom (depth != 0) i := by
  change tagAt depth i = _
  rw [tagAt_eq]
  cases depth <;> rfl

def perBranch (U : Ty) : Prop :=
  ∀ depth rank, ∀ C ∈ branches (Common.observeTy ((depth+2)+1) U),
    let Q := branchMeet C
    ProducerLeAt rowLe rank Q (domain (FreshBit.atom (depth != 0) (next (tags Q))))

/-- No support premise: every finite branch computes its own fresh
label. All depths and ranks still occur in the condition. -/
theorem arbitrary_candidate (U : Ty) :
    (∀ a, guards U (knownDomain a)) ↔ guards U (knownDomain .top) ∧ perBranch U := by
  constructor
  · intro all
    refine ⟨all .top,?_⟩
    intro d r C found
    let Q := branchMeet C
    let j := next (tags Q)
    have seen := all (tagged j) (d+2) r C found
    rw [domain_observe,chosen_tag] at seen
    exact seen
  · rintro ⟨fixed,adapt⟩ a depth rank C found
    by_cases shallow : depth < 2
    · rw [RankBoundary.shallow depth shallow a .top]
      exact fixed depth rank C found
    · have de : depth = (depth-2)+2 := by omega
      have found' : C ∈ branches (Common.observeTy (((depth-2)+2)+1) U) := by
        rw [← de]; exact found
      let Q := branchMeet C
      have all := (exact_test Q rank (next (tags Q)) ((depth-2) != 0) (next_fresh _)).mpr
        (adapt (depth-2) rank C found')
      have test := all (Common.observeTy (depth-2) a)
      have source : Common.observeTy depth (knownDomain a) = domain (Common.observeTy (depth-2) a) := by
        simpa only [← de] using domain_observe (depth-2) a
      exact source ▸ test

theorem real_check (key : Nat) (out : Computation) :
    Declarative (input key 0 1) out ↔
      Subtype (arrow .top Common.rowEmpty unitTy (row key)) out.1 ∧
        guards out.1 (knownDomain .top) ∧ perBranch out.1 :=
  (ArgumentProjection.real_condition key out).trans (and_congr Iff.rfl (arbitrary_candidate out.1))

/-- A fixed upper with known uniform support admits a single adaptive
substitution across all depths/ranks, not one different label per probe. -/
theorem uniform_candidate (U : Ty) (S : List Nat) (valid : supported U S) :
    (∀ a, guards U (knownDomain a)) ↔ guards U (knownDomain (tagged (next S))) := by
  constructor
  · exact fun all => all _
  · intro test a depth rank C found
    by_cases small : depth < 2
    · rw [RankBoundary.shallow depth small a (tagged (next S))]
      exact test depth rank C found
    · have de : depth = (depth-2)+2 := by omega
      have testDepth (b : Ty) :
          Common.observeTy depth (knownDomain b) = domain (Common.observeTy (depth-2) b) := by
        simpa only [← de] using domain_observe (depth-2) b
      have sees := test depth rank C found
      rw [testDepth,chosen_tag] at sees
      let Q := branchMeet C
      have absent : next S ∉ tags Q :=
        fun h => next_fresh S (guarded_support U S valid (depth+1) C found h)
      have all := (exact_test Q rank (next S) ((depth-2) != 0) absent).mpr sees
      rw [testDepth]
      exact all _

/-- Exact equivalence for the *existing* declarative source and a
supplied candidate with a uniform support witness; no result scheme
or actual executable return is assumed. -/
theorem one_check (key : Nat) (out : Computation) (S : List Nat) (valid : supported out.1 S) :
    Declarative (input key 0 1) out ↔
      Subtype (arrow (knownDomain (tagged (next S))) Common.rowEmpty unitTy (row key)) out.1 :=
  (ArgumentProjection.real_condition key out).trans
    ((and_congr Iff.rfl (uniform_candidate out.1 S valid)).trans
      (outer_exact out.1 _ _ _ _).symm)

theorem closed_check (key : Nat) (body : CommonSyntax.Graph Common.Row (Fin n)) (root : Fin n)
    (immediate : Common.Row) :
    Declarative (input key 0 1) (close body root,immediate) ↔
      Subtype (arrow (knownDomain (tagged (next (support body)))) Common.rowEmpty unitTy (row key))
        (close body root) :=
  one_check key (close body root,immediate) (support body) (close_supported body root)

end Yulang.I143.C681.CandidateCheck
