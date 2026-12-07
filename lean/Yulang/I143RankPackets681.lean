import Yulang.I143ArgumentProjection681

/-! Dual finite-rank elimination and shared-argument packets. Arrow
arguments use the predecessor rank; result observations do not. The
finite subtype comparisons are the original contextual comparisons. -/
namespace Yulang.I143.C681.RankPackets

open Common (Row rowLe)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep ProducerLeAt
  producerLeAt_iff_probe)
open Rectangles (T branches branchHolds accepts product probe_exact)
open ArgumentProjection (branch_forces branchMeet)

def outputs : T → List (List T)
  | .bottom => [[]]
  | .arrow _ _ b _ => [[b]]
  | .union l r => product (outputs l) (outputs r)
  | .inter l r => outputs l ++ outputs r
  | .mask _ t => outputs t
  | _ => []

def holds (p : T → Prop) (xs : List T) : Prop :=
  ∀ x ∈ xs, p x

def anyBranch (p : T → Prop) (bs : List (List T)) : Prop :=
  ∃ C ∈ bs, holds p C

private theorem anyProduct (p : T → Prop) (a b : List (List T)) :
    anyBranch p (product a b) ↔ anyBranch p a ∧ anyBranch p b := by
  constructor
  · rintro ⟨C,found,valid⟩
    obtain ⟨l,lm,h⟩ := List.mem_flatMap.mp found
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨l,lm,fun x m => valid x (List.mem_append_left _ m)⟩,
      ⟨r,rm,fun x m => valid x (List.mem_append_right _ m)⟩⟩
  · rintro ⟨⟨l,lm,left⟩,⟨r,rm,right⟩⟩
    exact ⟨l++r,List.mem_flatMap.mpr ⟨l,lm,List.mem_map.mpr ⟨r,rm,rfl⟩⟩,
      fun x m => (List.mem_append.mp m).elim (left x) (right x)⟩

private theorem anyAppend (p : T → Prop) (a b : List (List T)) :
    anyBranch p (a++b) ↔ anyBranch p a ∨ anyBranch p b := by
  constructor
  · rintro ⟨C,found,v⟩
    exact (List.mem_append.mp found).elim (fun m => Or.inl ⟨C,m,v⟩) (fun m => Or.inr ⟨C,m,v⟩)
  · rintro (⟨C,m,v⟩|⟨C,m,v⟩)
    · exact ⟨C,List.mem_append_left _ m,v⟩
    · exact ⟨C,List.mem_append_right _ m,v⟩

private theorem masked_out_union (l r : T) (rank : Nat) (e : CommonFinite.Environment Row)
    (m : List Nat) (o : CommonFinite.Observation Row) :
    MaskedProbeAt rowLe rank e m (.union l r) (.arrowResult o) ↔
      MaskedProbeAt rowLe rank e m l (.arrowResult o) ∧
      MaskedProbeAt rowLe rank e m r (.arrowResult o) := by cases rank <;> rfl

private theorem masked_out_inter (l r : T) (rank : Nat) (e : CommonFinite.Environment Row)
    (m : List Nat) (o : CommonFinite.Observation Row) :
    MaskedProbeAt rowLe rank e m (.inter l r) (.arrowResult o) ↔
      MaskedProbeAt rowLe rank e m l (.arrowResult o) ∨
      MaskedProbeAt rowLe rank e m r (.arrowResult o) := by cases rank <;> rfl

theorem out_exact_mask (t : T) (rank : Nat) (e : CommonFinite.Environment Row)
    (mask : List Nat) (o : CommonFinite.Observation Row) :
    MaskedProbeAt rowLe rank e mask t (.arrowResult o) ↔
      anyBranch (fun T => ProbeAt rowLe rank e T o) (outputs t) := by
  induction t generalizing mask
  case union l r il ir =>
    exact (masked_out_union _ _ _ _ _ _).trans ((and_congr (il mask) (ir mask)).trans
      (anyProduct _ _ _).symm)
  case inter l r il ir =>
    exact (masked_out_inter _ _ _ _ _ _).trans ((or_congr (il mask) (ir mask)).trans
      (anyAppend _ _ _).symm)
  case mask more t ih =>
    have strip : MaskedProbeAt rowLe rank e mask (.mask more t) (.arrowResult o) ↔
        MaskedProbeAt rowLe rank e (mask ++ more) t (.arrowResult o) := by cases rank <;> rfl
    exact strip.trans (ih _)
  all_goals
    cases rank <;> simp [outputs,anyBranch,holds,MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep]

theorem out_exact (t : T) (rank : Nat) (e : CommonFinite.Environment Row)
    (o : CommonFinite.Observation Row) :
    ProbeAt rowLe rank e t (.arrowResult o) ↔
      anyBranch (fun T => ProbeAt rowLe rank e T o) (outputs t) := by
  have same := out_exact_mask t rank e [] o
  cases rank <;> exact same

def branchUnion : List T → T
  | [] => .bottom
  | x :: xs => .union x (branchUnion xs)

theorem union_probe (parts : List T) (rank : Nat) (e : CommonFinite.Environment Row)
    (o : CommonFinite.Observation Row) :
    ProbeAt rowLe rank e (branchUnion parts) o ↔ holds (fun T => ProbeAt rowLe rank e T o) parts := by
  induction parts with
  | nil => simp [branchUnion,holds]
  | cons x xs ih =>
    exact (CommonFinite.probeAt_union _ _ _ _).trans ((and_congr Iff.rfl ih).trans
      (by simp [holds,List.mem_cons,or_imp,forall_and]))

def low (rank : Nat) (A U : T) : Prop :=
  ∀ C ∈ branches U, ProducerLeAt rowLe rank (branchMeet C) A

def high (rank : Nat) (R U : T) : Prop :=
  ∀ C ∈ outputs U, ProducerLeAt rowLe rank R (branchUnion C)

theorem result_forces (U R : T) (rank : Nat) :
    (∀ e o, ProbeAt rowLe rank e U (.arrowResult o) → ProbeAt rowLe rank e R o) ↔
      high rank R U := by
  constructor
  · intro all C found
    apply (producerLeAt_iff_probe rank _ _).mpr
    intro e o vis
    exact all e o ((out_exact U rank e o).mpr ⟨C,found,(union_probe C rank e o).mp vis⟩)
  · intro all e o seen
    obtain ⟨C,found,h⟩ := (out_exact U rank e o).mp seen
    exact (producerLeAt_iff_probe rank _ _).mp (all C found) e o ((union_probe C rank e o).mpr h)

theorem source_arrow (rank : Nat) (A R U : T) (ri ro : Row) :
    ProducerLeAt rowLe (rank+1) (.arrow A ri R ro) U ↔
      ProducerLeAt rowLe (rank+1) (.arrow .top ri .bottom ro) U ∧ low rank A U ∧ high (rank+1) R U := by
  constructor
  · intro valid
    refine ⟨?_,?_,?_⟩
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro e o vis
      have actual := (producerLeAt_iff_probe _ _ _).mp valid e o vis
      cases o <;> try exact actual
      case arrowArgument name =>
        intro ctx innerDemand seen
        cases rank <;> cases innerDemand <;>
          first | exact CommonFinite.probeAt_trivial _ _ | contradiction
      case arrowResult obs =>
        change ProbeAt rowLe (rank+1) e (.bottom : T) obs
        exact CommonFinite.probeAt_bottom _ _
    · apply (branch_forces U A rank).mp
      intro e name vis
      exact (producerLeAt_iff_probe rank _ _).mpr
        ((producerLeAt_iff_probe _ _ _).mp valid e (.arrowArgument name) vis)
    · apply (result_forces U R (rank+1)).mp
      intro e obs vis
      exact (producerLeAt_iff_probe _ _ _).mp valid e (.arrowResult obs) vis
  · rintro ⟨fixed,lows,highs⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o vis
    have base := (producerLeAt_iff_probe _ _ _).mp fixed e o vis
    cases o <;> try exact base
    case arrowArgument name =>
      exact (producerLeAt_iff_probe rank _ _).mp ((branch_forces _ _ rank).mpr lows e name vis)
    case arrowResult obs =>
      exact (result_forces _ _ (rank+1)).mpr highs e obs vis

private theorem at_trans (rank : Nat) {a b c : T}
    (left : ProducerLeAt rowLe rank a b) (right : ProducerLeAt rowLe rank b c) :
    ProducerLeAt rowLe rank a c :=
  (producerLeAt_iff_probe rank _ _).mpr (fun e obs seen =>
    (producerLeAt_iff_probe rank _ _).mp left e obs ((producerLeAt_iff_probe rank _ _).mp right e obs seen))

/-- The dual result: checking the target's *actual* input is enough
to pick a branch representing every context at a fixed rank. -/
theorem target_arrow (rank : Nat) (Targ A R : T) (ri ro : Row) :
    ProducerLeAt rowLe (rank+1) Targ (.arrow A ri R ro) ↔
      ProducerLeAt rowLe (rank+1) Targ (.arrow .bottom ri R ro) ∧ accepts rank A (branches Targ) := by
  constructor
  · intro valid
    constructor
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro e o seen
      apply (producerLeAt_iff_probe _ _ _).mp valid e o
      cases o <;> try exact seen
      case arrowArgument =>
        exact fun ctx obs _ => seen ctx obs (CommonFinite.probeAt_bottom rank _)
    · let e : CommonFinite.Environment Row := ⟨fun _ => A,fun _ => []⟩
      have aim : ProbeAt rowLe (rank+1) e (.arrow A ri R ro) (.arrowArgument 0) :=
        fun _ _ h => h
      exact (probe_exact Targ rank e 0).mp
        ((producerLeAt_iff_probe _ _ _).mp valid e (.arrowArgument 0) aim)
  · rintro ⟨fixed,⟨C,found,via⟩⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o demand
    cases o <;> try exact (producerLeAt_iff_probe _ _ _).mp fixed e _ demand
    case arrowArgument name =>
      apply (probe_exact Targ rank e name).mpr
      have domain := (producerLeAt_iff_probe rank _ _).mpr demand
      exact ⟨C,found,fun x mem => at_trans rank domain (via x mem)⟩

/-- At rank >= 2, the repeated input/output occurrence is the same X
in all three tests. There is no independent choice of lower and upper
instantiation. The inner negative rank is deliberately not rounded. -/
theorem repeat_domain (rank : Nat) (Q X : T) :
    ProducerLeAt rowLe (rank+2) Q (.arrow (.arrow X Common.rowEmpty X Common.rowEmpty)
      Common.rowEmpty .bottom Common.rowEmpty) ↔
      ProducerLeAt rowLe (rank+2) Q (.arrow .bottom Common.rowEmpty .bottom Common.rowEmpty) ∧
      ∃ C ∈ branches Q, ∀ D ∈ C,
        ProducerLeAt rowLe (rank+1) (.arrow .top Common.rowEmpty .bottom Common.rowEmpty) D ∧
          low rank X D ∧ high (rank+1) X D := by
  rw [target_arrow]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨C,found,comparisons⟩
    exact ⟨C,found,fun D m => (source_arrow rank X X D _ _).mp (comparisons D m)⟩
  · rintro ⟨C,found,packet⟩
    exact ⟨C,found,fun D m => (source_arrow rank X X D _ _).mpr (packet D m)⟩

end Yulang.I143.C681.RankPackets
