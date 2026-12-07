import Yulang.I143UnboundedBundles681

/-! At a given finite query, a fresh tag is a sufficient single
adaptive test even for arbitrary X in the repeated arrow. The proof
does not assert that X itself is a tag bundle. -/
namespace Yulang.I143.C681.FreshUniversal

open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open Rectangles (T branches)
open AdaptiveTags (tags)
open FreshBit (atom trim)
open StableTagSupport (branch_support meet_support)
open UnboundedBundles (union_support output_support source_zero)
open RankPackets (outputs branchUnion source_arrow target_arrow)
open ArgumentProjection (branchMeet)

def everyProbe (Q : T) : Prop :=
  ∀ (e : CommonFinite.Environment Row) p m o, MaskedProbeStep rowLe e p m Q o

/-- A fresh tag observation cannot come from a named variant head of
Q. Following its Boolean conditions back gives a combination of
bottom branches that accepts *all* probes, even with arbitrary masks. -/
theorem root_fresh (Q : T) (i : Nat) (absent : i ∉ tags Q)
    (e : CommonFinite.Environment Row) (p : T → T → Prop) (m : List Nat)
    (seen : MaskedProbeStep rowLe e p m Q (.variant i .trivial)) :
    everyProbe Q := by
  induction Q generalizing m with
  | bottom => intro ctx order hidden o; cases o <;> exact True.intro
  | union l r il ir =>
    have left : everyProbe l := il (fun h => absent (List.mem_append_left _ h)) m seen.1
    have right : everyProbe r := ir (fun h => absent (List.mem_append_right _ h)) m seen.2
    intro ctx order hidden o
    cases o <;> first | exact True.intro | exact ⟨left ctx order hidden _,right ctx order hidden _⟩
  | inter l r il ir =>
    have either : everyProbe l ∨ everyProbe r :=
      seen.elim (fun h => Or.inl (il (fun h => absent (List.mem_append_left _ h)) m h))
        (fun h => Or.inr (ir (fun h => absent (List.mem_append_right _ h)) m h))
    intro ctx order hidden o
    cases o <;> first | exact True.intro |
      exact either.elim (fun h => Or.inl (h ctx order hidden _)) (fun h => Or.inr (h ctx order hidden _))
  | mask extra inner ih =>
    have all := ih absent (m++extra) seen
    intro ctx order hidden o
    cases o <;> first | exact True.intro | exact all ctx order (hidden++extra) _
  | variant k payload =>
    exact False.elim (absent ((seen.1) ▸ List.mem_cons_self))
  | base | top | pair | emptyRecord | exactEmpty | record | recordDefault | arrow =>
    exact False.elim seen

theorem lower_from_fresh (Q X : T) (rank i : Nat) (rich : Bool)
    (absent : i ∉ tags Q) (visible : ProducerLeAt rowLe rank Q (atom rich i)) :
    ProducerLeAt rowLe rank Q X := by
  let e : CommonFinite.Environment Row := ⟨fun _ => .top,fun _ => []⟩
  have test : ProbeAt rowLe rank e (atom rich i) (.variant i .trivial) := by
    cases rank <;> cases rich <;> exact ⟨rfl,True.intro⟩
  have actual := (producerLeAt_iff_probe rank _ _).mp visible e (.variant i .trivial) test
  have all : everyProbe Q := by
    cases rank with
    | zero => exact root_fresh Q i absent e _ [] actual
    | succ rank => exact root_fresh Q i absent e _ [] actual
  apply (producerLeAt_iff_probe rank _ _).mpr
  intro ctx obs _
  cases rank <;> exact all ctx _ [] obs

theorem atom_to_top (Q : T) (rank i : Nat) (rich : Bool)
    (absent : i ∉ tags Q) (sufficient : ProducerLeAt rowLe rank (atom rich i) Q) :
    ProducerLeAt rowLe rank .top Q := by
  have single : ProducerLeAt rowLe rank (TagBundles.bundle rich [i]) Q := by
    apply (producerLeAt_iff_probe rank _ _).mpr
    intro e o seen
    exact (FreshBit.bundle_probe _ rich rank e o).mpr
      (Or.inr ⟨i,List.mem_cons_self,(producerLeAt_iff_probe rank _ _).mp sufficient e o seen⟩)
  have reduced := (FreshBit.source_trim (tags Q) [i] Q rich rank (fun _ m => m)).mp single
  have empty : trim (tags Q) [i] = [] := by simp [trim,absent]
  rw [empty] at reduced
  exact reduced

theorem upper_from_fresh (Q X : T) (rank i : Nat) (rich : Bool)
    (absent : i ∉ tags Q) (sufficient : ProducerLeAt rowLe rank (atom rich i) Q) :
    ProducerLeAt rowLe rank X Q := by
  have topCase := (producerLeAt_iff_probe rank _ _).mp (atom_to_top Q rank i rich absent sufficient)
  apply (producerLeAt_iff_probe rank _ _).mpr
  intro e o seen
  have obs := topCase e o seen
  cases rank <;> cases o <;> first | exact CommonFinite.probeAt_trivial _ _ | contradiction

def self (X : T) : T := .arrow X Common.rowEmpty X Common.rowEmpty

def domain (X : T) : T := .arrow (self X) Common.rowEmpty .bottom Common.rowEmpty

private theorem high_fresh (D X : T) (rank i : Nat) (rich : Bool) (absent : i ∉ tags D) :
    RankPackets.high rank (atom rich i) D → RankPackets.high rank X D := by
  intro bundle C found
  apply upper_from_fresh _ _ rank i rich
  · intro h
    exact absent (union_support C (tags D) (fun x m => output_support D C found x m) h)
  · exact bundle C found

private theorem low_fresh (D X : T) (rank i : Nat) (rich : Bool) (absent : i ∉ tags D) :
    RankPackets.low rank (atom rich i) D → RankPackets.low rank X D := by
  intro bundle C found
  apply lower_from_fresh _ _ rank i rich
  · intro h
    exact absent (meet_support C (tags D) (fun x m => branch_support D C found x m) h)
  · exact bundle C found

theorem self_fresh (D X : T) (rank i : Nat) (rich : Bool) (absent : i ∉ tags D)
    (test : ProducerLeAt rowLe rank (self (atom rich i)) D) :
    ProducerLeAt rowLe rank (self X) D := by
  cases rank with
  | zero =>
    have both := (source_zero _ _ D _ _).mp test
    exact (source_zero _ _ D _ _).mpr ⟨both.1,high_fresh D X 0 i rich absent both.2⟩
  | succ n =>
    have both := (source_arrow n _ _ D _ _).mp test
    exact (source_arrow n _ _ D _ _).mpr
      ⟨both.1,low_fresh D X n i rich absent both.2.1,high_fresh D X (n+1) i rich absent both.2.2⟩

theorem exact_test (Q : T) (rank i : Nat) (rich : Bool) (absent : i ∉ tags Q) :
    (∀ X : T, ProducerLeAt rowLe rank Q (domain X)) ↔
      ProducerLeAt rowLe rank Q (domain (atom rich i)) := by
  constructor
  · exact fun all => all _
  · intro test X
    cases rank with
    | zero => exact (RankBoundary.zero_ignores_input Q _ _ _ _ _).mp test
    | succ r =>
      obtain ⟨fixed,C,found,cond⟩ := (target_arrow r Q _ _ _ _).mp test
      refine (target_arrow r Q _ _ _ _).mpr ⟨fixed,C,found,fun D m => self_fresh D X r i rich ?_ (cond D m)⟩
      intro inD
      exact absent (branch_support Q C found D m inD)

end Yulang.I143.C681.FreshUniversal
