import Yulang.I143CandidateCheck681

/-! Concrete least upper for the actual compact repeated-axis family.
This differs from representing its probe union. The envelope is not
required to occur as an actual finite tuple of binder assignments. -/
namespace Yulang.I143.C681.ConcreteEnvelope

open Common (Ty Row Subtype rowLe arrow)
open CommonFinite (ProducerLeAt)
open Rectangles (T branches)
open RankPackets (low high source_arrow target_arrow outputs branchUnion)
open ArgumentProjection (knownDomain guards outer_exact branchMeet observeArrow)
open FreshUniversal (domain lower_from_fresh upper_from_fresh)
open FreshBit (atom)
open AdaptiveTags (tags next next_fresh)
open StableTagSupport (branch_support meet_support)
open UnboundedBundles (output_support union_support source_zero)
open Yulang.I143.C679.NoFiniteProbes (edge)
open Yulang.I143.C679
open CommonEffectTypeNormalisation (bottom_subtype subtype_top)

private abbrev empty := Common.rowEmpty

private theorem replace_low (D X : T) (n j : Nat) (rich : Bool) (absent : j ∉ tags D)
    (found : low n (atom rich j) D) : low n X D := by
  intro L inD
  apply lower_from_fresh _ _ n j rich
  · intro h
    exact absent (meet_support L (tags D) (fun part m => branch_support D L inD part m) h)
  · exact found L inD

private theorem replace_high (D X : T) (n j : Nat) (rich : Bool) (absent : j ∉ tags D)
    (found : high n (atom rich j) D) : high n X D := by
  intro H inD
  apply upper_from_fresh _ _ n j rich
  · intro h
    exact absent (union_support H (tags D) (fun part m => output_support D H inD part m) h)
  · exact found H inD

/-- The inner input and output can now be replaced independently.
The same branch is used for both comparisons. -/
theorem inner_replace (D L R : T) (rank j : Nat) (rich : Bool) (absent : j ∉ tags D)
    (atFresh : ProducerLeAt rowLe rank (FreshUniversal.self (atom rich j)) D) :
    ProducerLeAt rowLe rank (.arrow L empty R empty) D := by
  cases rank with
  | zero =>
    have both := (source_zero _ _ D _ _).mp atFresh
    exact (source_zero _ _ D _ _).mpr ⟨both.1,replace_high D R 0 j rich absent both.2⟩
  | succ n =>
    have all := (source_arrow n _ _ D _ _).mp atFresh
    exact (source_arrow n _ _ D _ _).mpr
      ⟨all.1,replace_low D L n j rich absent all.2.1,replace_high D R (n+1) j rich absent all.2.2⟩

theorem domain_replace (Q L R : T) (rank j : Nat) (rich : Bool) (absent : j ∉ tags Q)
    (atFresh : ProducerLeAt rowLe rank Q (domain (atom rich j))) :
    ProducerLeAt rowLe rank Q (.arrow (.arrow L empty R empty) empty .bottom empty) := by
  cases rank with
  | zero => exact (RankBoundary.zero_ignores_input Q _ _ _ _ _).mp atFresh
  | succ n =>
    obtain ⟨fixed,C,inQ,cond⟩ := (target_arrow n Q _ _ _ _).mp atFresh
    refine (target_arrow n Q _ _ _ _).mpr ⟨fixed,C,inQ,fun D m => inner_replace D L R n j rich ?_ (cond D m)⟩
    exact fun jD => absent (branch_support Q C inQ D m jD)

def envelopeDomain : Ty := edge (edge .bottom .top) .bottom

theorem envelope_shallow (d : Nat) (small : d < 2) :
    Common.observeTy d envelopeDomain = Common.observeTy d (knownDomain .top) := by
  have cases : d = 0 ∨ d = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem envelope_deep (d : Nat) :
    Common.observeTy (d+2) envelopeDomain =
      .arrow (.arrow .bottom empty .top empty) empty .bottom empty := by
  unfold envelopeDomain edge
  have dEq : d+2 = (d+1)+1 := by omega
  rw [dEq,observeArrow,observeArrow]
  rfl

theorem domain_lower (a : Ty) : Subtype envelopeDomain (knownDomain a) :=
  ArrowJoin.arrow_mono _ _
    (ArrowJoin.arrow_mono _ _ (bottom_subtype _) (subtype_top _)) (Common.subtype_refl _)

/-- A scoped least upper in the existing concrete carrier, not an exact
representation of the union of every single probe pattern. -/
theorem least (U R : Ty) (ri ro : Row) :
    (∀ a, Subtype (arrow (knownDomain a) ri R ro) U) ↔
      Subtype (arrow envelopeDomain ri R ro) U := by
  constructor
  · intro all
    have base := (outer_exact U (knownDomain .top) R ri ro).mp (all .top)
    apply (outer_exact U envelopeDomain R ri ro).mpr
    refine ⟨base.1,?_⟩
    have adapt := (CandidateCheck.arbitrary_candidate U).mp
      (fun a => ((outer_exact U (knownDomain a) R ri ro).mp (all a)).2)
    intro d rank C found
    by_cases shallow : d < 2
    · rw [envelope_shallow d shallow]
      exact base.2 d rank C found
    · have de : d = (d-2)+2 := by omega
      have mem : C ∈ branches (Common.observeTy (((d-2)+2)+1) U) := by rw [← de]; exact found
      let Q := branchMeet C
      let j := next (tags Q)
      have ready := adapt.2 (d-2) rank C mem
      have comp := domain_replace Q .bottom .top rank j ((d-2) != 0) (next_fresh _) ready
      have shape : Common.observeTy d envelopeDomain =
          .arrow (.arrow .bottom empty .top empty) empty .bottom empty := by
        simpa only [← de] using envelope_deep (d-2)
      rw [shape]
      exact comp
  · intro bound a
    exact Common.subtype_trans
      (ArrowJoin.arrow_mono _ _ (domain_lower a) (Common.subtype_refl _)) bound

open C680.FreeAxisFamily (input unitTy row)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem actual_least (key : Nat) (out : Computation) :
    Declarative (input key 0 1) out ↔
      Subtype (arrow envelopeDomain empty unitTy (row key)) out.1 :=
  (C680.RepeatedPartial.actual_repeated key out).trans (least _ _ _ _)

end Yulang.I143.C681.ConcreteEnvelope
