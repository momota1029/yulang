import Yulang.I143FullySharedResume681

/-! An exact residual view of result observations for deeper alternating
arrow templates. The nonempty guard matters: top alone has a trivial
probe, but a source with no result branch need not have even that one. -/
namespace Yulang.I143.C681.ResultView

open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open Rectangles (T accepts branches)
open ArgumentProjection (branchMeet)
open RankPackets (outputs branchUnion out_exact union_probe target_arrow)

abbrev E := CommonFinite.Environment Row
abbrev O := CommonFinite.Observation Row

theorem meet_probe (xs : List T) (r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e (branchMeet xs) o ↔
      o = .trivial ∨ ∃ X ∈ xs, ProbeAt rowLe r e X o := by
  induction xs with
  | nil => cases r <;> cases o <;> simp [branchMeet,ProbeAt,ProbeStep,MaskedProbeStep]
  | cons X rest ih =>
    change ProbeAt rowLe r e (.inter X (branchMeet rest)) o ↔ _
    rw [CommonFinite.probeAt_inter,ih]
    constructor
    · rintro (first | trivial | ⟨Y,found,test⟩)
      · exact Or.inr ⟨X,List.mem_cons_self,first⟩
      · exact Or.inl trivial
      · exact Or.inr ⟨Y,List.mem_cons_of_mem _ found,test⟩
    · rintro (trivial | ⟨Y,found,test⟩)
      · exact Or.inr (Or.inl trivial)
      · rcases List.mem_cons.mp found with rfl | member
        · exact Or.inl test
        · exact Or.inr (Or.inr ⟨Y,member,test⟩)

def view (Q : T) : T := branchMeet ((outputs Q).map branchUnion)

theorem probe (Q : T) (r : Nat) (e : E) (o : O) :
    ProbeAt rowLe r e Q (.arrowResult o) ↔ outputs Q ≠ [] ∧ ProbeAt rowLe r e (view Q) o := by
  constructor
  · intro seen
    obtain ⟨C,m,h⟩ := (out_exact Q r e o).mp seen
    refine ⟨fun empty => ?_,(meet_probe _ r e o).mpr ?_⟩
    · rw [empty] at m
      cases m
    · exact Or.inr ⟨branchUnion C,List.mem_map.mpr ⟨C,m,rfl⟩,(union_probe C r e o).mpr h⟩
  · rintro ⟨nonempty,seen⟩
    apply (out_exact Q r e o).mpr
    rcases (meet_probe _ r e o).mp seen with rfl | ⟨v,m,h⟩
    · cases eq : outputs Q with
      | nil => exact False.elim (nonempty eq)
      | cons head tail =>
        exact ⟨head,List.mem_cons_self,fun T m => CommonFinite.probeAt_trivial _ _⟩
    · obtain ⟨C,found,rfl⟩ := List.mem_map.mp m
      exact ⟨C,found,(union_probe C r e o).mp h⟩

theorem result_order (Q R : T) (r : Nat) :
    (∀ e o, ProbeAt rowLe r e R o → ProbeAt rowLe r e Q (.arrowResult o)) ↔
      outputs Q ≠ [] ∧ ProducerLeAt rowLe r (view Q) R := by
  constructor
  · intro all
    let w : E := ⟨fun _ => .top,fun _ => []⟩
    refine ⟨((probe Q r w .trivial).mp (all w .trivial (CommonFinite.probeAt_trivial _ _))).1,?_⟩
    exact (producerLeAt_iff_probe r _ _).mpr (fun e o h => ((probe Q r e o).mp (all e o h)).2)
  · rintro ⟨nonempty,agree⟩ e o seen
    exact (probe Q r e o).mpr ⟨nonempty,(producerLeAt_iff_probe r _ _).mp agree e o seen⟩

/-- Both changing components of an arrow target are now separated.
Its result demand recurses at the same rank, its argument at one
less. This is a comparison theorem, not an inference continuation. -/
theorem target_full (Q A R : T) (ri ro : Row) (rank : Nat) :
    ProducerLeAt rowLe (rank+1) Q (.arrow A ri R ro) ↔
      ProducerLeAt rowLe (rank+1) Q (.arrow .bottom ri .top ro) ∧
      accepts rank A (branches Q) ∧ ProducerLeAt rowLe (rank+1) (view Q) R := by
  constructor
  · intro success
    obtain ⟨fixed,args⟩ := (target_arrow rank Q A R ri ro).mp success
    have res := (result_order Q R (rank+1)).mp (fun e o vis =>
      (producerLeAt_iff_probe _ _ _).mp fixed e (.arrowResult o) vis)
    refine ⟨?_,args,res.2⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    cases o <;> try exact (producerLeAt_iff_probe _ _ _).mp fixed e _ seen
    case arrowResult p =>
      have equal : p = .trivial := by cases p <;> first | rfl | contradiction
      rw [equal]
      exact (producerLeAt_iff_probe _ _ _).mp fixed e (.arrowResult .trivial)
        (by change ProbeAt rowLe (rank+1) e R .trivial; exact CommonFinite.probeAt_trivial _ _)
  · rintro ⟨loose,arguments,result⟩
    have nonempty : outputs Q ≠ [] := by
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      exact ((probe Q (rank+1) e .trivial).mp
        ((producerLeAt_iff_probe _ _ _).mp loose e (.arrowResult .trivial) (by trivial))).1
    apply (target_arrow rank Q A R ri ro).mpr
    refine ⟨?_,arguments⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    cases o <;> try exact (producerLeAt_iff_probe _ _ _).mp loose e _ seen
    case arrowResult p =>
      exact (result_order Q R (rank+1)).mpr ⟨nonempty,result⟩ e p seen

end Yulang.I143.C681.ResultView
