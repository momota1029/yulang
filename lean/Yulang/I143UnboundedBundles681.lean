import Yulang.I143FreshBit681
import Yulang.I143RankBoundary681

/-! No bound on the length of the homogeneous tag bundle is needed.
The same known support and one fresh-present bit suffice in the exact
mixed-rank condition, not just in a one-polarity approximation. -/
namespace Yulang.I143.C681.UnboundedBundles

open Common (Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open Rectangles (T branches)
open AdaptiveTags (tags next)
open RankPackets (outputs branchUnion high low source_arrow target_arrow repeat_domain)
open ArgumentProjection (branchMeet)
open StableTagSupport (branch_support meet_support)
open TagBundles (bundle repeatedBundle)
open FreshBit (representative)

def flip : T → T
  | .arrow a ri b ro => .arrow b ri a ro
  | .union a b => .union (flip a) (flip b)
  | .inter a b => .inter (flip a) (flip b)
  | .mask m t => .mask m (flip t)
  | t => t

theorem flip_branches (D : T) : branches (flip D) = outputs D := by
  induction D <;> simp [flip,branches,outputs, *]

theorem flip_tags (D : T) (i : Nat) : i ∈ tags (flip D) ↔ i ∈ tags D := by
  induction D <;> simp [flip,tags,List.mem_append, or_comm, *]

theorem output_support (D : T) (C : List T) (found : C ∈ outputs D)
    (part : T) (member : part ∈ C) : tags part ⊆ tags D := by
  rw [← flip_branches] at found
  intro i tag
  exact (flip_tags D i).mp (branch_support (flip D) C found part member tag)

theorem union_support (C : List T) (S : List Nat) (every : ∀ d ∈ C, tags d ⊆ S) :
    tags (branchUnion C) ⊆ S := by
  induction C with
  | nil => intro _ m; cases m
  | cons a rest ih =>
    intro x m
    rcases List.mem_append.mp m with here | held
    · exact every a List.mem_cons_self here
    · exact ih (fun d dm => every d (List.mem_cons_of_mem _ dm)) held

theorem low_same (D : T) (S xs : List Nat) (rich : Bool) (rank : Nat)
    (included : tags D ⊆ S) :
    low rank (bundle rich xs) D ↔ low rank (bundle rich (representative S xs)) D := by
  constructor
  · intro all C found
    exact (FreshBit.target_representative S xs (branchMeet C) rich rank
      (meet_support C S (fun d dm _ m => included (branch_support D C found d dm m)))).mp (all C found)
  · intro all C found
    exact (FreshBit.target_representative S xs (branchMeet C) rich rank
      (meet_support C S (fun d dm _ m => included (branch_support D C found d dm m)))).mpr (all C found)

theorem high_same (D : T) (S xs : List Nat) (rich : Bool) (rank : Nat)
    (included : tags D ⊆ S) :
    high rank (bundle rich xs) D ↔ high rank (bundle rich (representative S xs)) D := by
  constructor
  · intro all C found
    exact (FreshBit.source_representative S xs (branchUnion C) rich rank
      (union_support C S (fun d dm _ m => included (output_support D C found d dm m)))).mp (all C found)
  · intro all C found
    exact (FreshBit.source_representative S xs (branchUnion C) rich rank
      (union_support C S (fun d dm _ m => included (output_support D C found d dm m)))).mpr (all C found)

theorem source_zero (A R U : T) (ri ro : Row) :
    ProducerLeAt rowLe 0 (.arrow A ri R ro) U ↔
      ProducerLeAt rowLe 0 (.arrow .top ri .bottom ro) U ∧ high 0 R U := by
  constructor
  · intro valid
    constructor
    · apply (producerLeAt_iff_probe 0 _ _).mpr
      intro e o seen
      have obs := (producerLeAt_iff_probe 0 _ _).mp valid e o seen
      cases o <;> try exact obs
      case arrowResult p =>
        change ProbeAt rowLe 0 e (.bottom : T) p
        exact CommonFinite.probeAt_bottom _ _
    · apply (RankPackets.result_forces U R 0).mp
      intro e p seen
      exact (producerLeAt_iff_probe 0 _ _).mp valid e (.arrowResult p) seen
  · rintro ⟨fixed,up⟩
    apply (producerLeAt_iff_probe 0 _ _).mpr
    intro e o seen
    have obs := (producerLeAt_iff_probe 0 _ _).mp fixed e o seen
    cases o <;> try exact obs
    case arrowResult p =>
      exact (RankPackets.result_forces U R 0).mpr up e p seen

def inArrow (rich : Bool) (xs : List Nat) : T :=
  .arrow (bundle rich xs) Common.rowEmpty (bundle rich xs) Common.rowEmpty

private theorem in_zero (D : T) (S xs : List Nat) (rich : Bool) (held : tags D ⊆ S) :
    ProducerLeAt rowLe 0 (inArrow rich xs) D ↔
      ProducerLeAt rowLe 0 (inArrow rich (representative S xs)) D := by
  unfold inArrow
  exact (source_zero (bundle rich xs) (bundle rich xs) D _ _).trans
    ((and_congr Iff.rfl (high_same D S xs rich 0 held)).trans
      (source_zero (bundle rich (representative S xs)) (bundle rich (representative S xs)) D _ _).symm)

private theorem in_positive (D : T) (S xs : List Nat) (rich : Bool) (rank : Nat)
    (held : tags D ⊆ S) :
    (ProducerLeAt rowLe (rank+1) (.arrow .top Common.rowEmpty .bottom Common.rowEmpty) D ∧
      low rank (bundle rich xs) D ∧ high (rank+1) (bundle rich xs) D) ↔
    (ProducerLeAt rowLe (rank+1) (.arrow .top Common.rowEmpty .bottom Common.rowEmpty) D ∧
      low rank (bundle rich (representative S xs)) D ∧
      high (rank+1) (bundle rich (representative S xs)) D) :=
  and_congr Iff.rfl
    (and_congr (low_same D S xs rich rank held) (high_same D S xs rich (rank+1) held))

theorem bounded_by_support (Q : T) (S xs : List Nat) (rich : Bool) (rank : Nat)
    (held : tags Q ⊆ S) :
    ProducerLeAt rowLe rank Q (repeatedBundle rich xs) ↔
      ProducerLeAt rowLe rank Q (repeatedBundle rich (representative S xs)) := by
  cases rank with
  | zero =>
    exact RankBoundary.zero_ignores_input Q _ _ _ _ _
  | succ rank =>
    cases rank with
    | zero =>
      have same : Rectangles.accepts 0 (inArrow rich xs) (branches Q) ↔
          Rectangles.accepts 0 (inArrow rich (representative S xs)) (branches Q) := by
        constructor
        · rintro ⟨C,found,all⟩
          refine ⟨C,found,fun D m => (in_zero D S xs rich ?_).mp (all D m)⟩
          exact fun _ tag => held (branch_support Q C found D m tag)
        · rintro ⟨C,found,all⟩
          refine ⟨C,found,fun D m => (in_zero D S xs rich ?_).mpr (all D m)⟩
          exact fun _ tag => held (branch_support Q C found D m tag)
      exact (target_arrow 0 Q (inArrow rich xs) .bottom _ _).trans
        ((and_congr Iff.rfl same).trans
          (target_arrow 0 Q (inArrow rich (representative S xs)) .bottom _ _).symm)
    | succ rank =>
      unfold repeatedBundle
      rw [repeat_domain,repeat_domain]
      apply and_congr Iff.rfl
      constructor
      · rintro ⟨C,found,all⟩
        refine ⟨C,found,fun D m => (in_positive D S xs rich rank ?_).mp (all D m)⟩
        exact fun _ tag => held (branch_support Q C found D m tag)
      · rintro ⟨C,found,all⟩
        refine ⟨C,found,fun D m => (in_positive D S xs rich rank ?_).mpr (all D m)⟩
        exact fun _ tag => held (branch_support Q C found D m tag)

end Yulang.I143.C681.UnboundedBundles
