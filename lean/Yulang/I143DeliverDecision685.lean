import Yulang.I143EmptyDomainDecision685

namespace Yulang.I143.C685.DeliverDecision
open Common (Row rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open ArrowShape (E O atStep probe_eq)
open Yulang.I143.C684

def bottomLike : T → Bool
  | .bottom => true
  | .union a b => bottomLike a && bottomLike b
  | .inter a b => bottomLike a || bottomLike b
  | .mask _ t => bottomLike t
  | _ => false

def canDeliver : T → Bool
  | .bottom => true
  | .arrow _ _ b _ => bottomLike b
  | .union a b => canDeliver a && canDeliver b
  | .inter a b => canDeliver a || canDeliver b
  | .mask _ t => canDeliver t
  | _ => false

private theorem impossible_bool (t : T) (e : E) (a : T → T → Prop) (m : List Nat) :
    MaskedProbeStep rowLe e a m t .impossible ↔ bottomLike t = true := by
  induction t generalizing m <;>
    simp_all [bottomLike,MaskedProbeStep,Bool.and_eq_true,Bool.or_eq_true]

private theorem deliver_bool (t : T) (e : E) (a : T → T → Prop) (m : List Nat) :
    MaskedProbeStep rowLe e a m t (.arrowResult .impossible) ↔ canDeliver t = true := by
  induction t generalizing m <;>
    simp_all [canDeliver,MaskedProbeStep,Bool.and_eq_true,Bool.or_eq_true]
  case arrow A ri B ro ia ib => exact impossible_bool B e a []

theorem delivers_iff (t : T) (e : E) (r : Nat) :
    ProbeAt rowLe r e t (.arrowResult .impossible) ↔ canDeliver t = true := by
  rw [probe_eq]
  exact deliver_bool t e _ []

private theorem bottom_all (t : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (h : bottomLike t = true) : MaskedProbeStep rowLe e a m t o := by
  induction t generalizing m with
  | bottom => cases o <;> trivial
  | union l r il ir =>
    simp only [bottomLike,Bool.and_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ⟨il m h.1,ir m h.2⟩
  | inter l r il ir =>
    simp only [bottomLike,Bool.or_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact h.elim (fun m' => Or.inl (il m m')) (fun m' => Or.inr (ir m m'))
  | mask more t ih =>
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ih (m ++ more) h
  | _ => contradiction

private theorem lift_shell (t : T) (ok : EmptyRows.Empty t) (e : E) (r : Nat) (m : List Nat) (o : O)
    (h : canDeliver t = true)
    (shell : MaskedProbeStep rowLe e (atStep r) [] (.arrow .bottom rowEmpty .bottom rowEmpty) o) :
    MaskedProbeStep rowLe e (atStep r) m t o := by
  induction t generalizing m with
  | bottom => cases o <;> trivial
  | union l r il ir =>
    simp only [canDeliver,Bool.and_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ⟨il ok.1 m h.1,ir ok.2 m h.2⟩
  | inter l r il ir =>
    simp only [canDeliver,Bool.or_eq_true] at h
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact h.elim (fun m' => Or.inl (il ok.1 m m')) (fun m' => Or.inr (ir ok.2 m m'))
  | mask more t ih =>
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ih ok (m ++ more) h
  | arrow a ri b ro =>
    cases o <;> simp only [MaskedProbeStep] at shell ⊢ <;> try exact shell
    · exact ArrowShape.arg_of_bottom r _ _ shell
    · exact bottom_all b e _ [] _ h
    · exact Common.rowLe_trans shell (Common.rowEmpty_le _)
    · exact (ok.1.symm ▸ shell : rowLe ro _)
  | _ => contradiction

theorem shell (Q : T) (ok : EmptyRows.Empty Q) (r : Nat) :
    ProducerLeAt rowLe r Q (.arrow .bottom rowEmpty .bottom rowEmpty) ↔ canDeliver Q = true := by
  constructor
  · intro cmp
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    have want : ProbeAt rowLe r e (.arrow .bottom rowEmpty .bottom rowEmpty : T) (.arrowResult .impossible) := by
      cases r <;> trivial
    exact (delivers_iff Q e r).mp ((producerLeAt_iff_probe r _ _).mp cmp e _ want)
  · intro h
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    rw [probe_eq] at seen ⊢
    exact lift_shell Q ok e r [] o h seen

def snapshot (d r : Nat) (Q : T) : Bool :=
  canDeliver Q && (if d = 0 ∨ r = 0 then true else EmptyDomainDecision.decideBranch Q)

theorem snapshot_exact (Q : T) (ok : EmptyRows.Empty Q) (d r : Nat) :
    ProducerLeAt rowLe r Q (Common.observeTy d RankOne.candidate) ↔ snapshot d r Q = true := by
  cases d with
  | zero =>
    change ProducerLeAt rowLe r Q (.arrow .bottom rowEmpty .bottom rowEmpty) ↔ snapshot 0 r Q = true
    simpa only [snapshot,true_or,ite_true,Bool.and_true] using shell Q ok r
  | succ d =>
    rw [RankOne.candSucc]
    cases r with
    | zero =>
      simp only [snapshot,Nat.succ_ne_zero,false_or,ite_true,Bool.and_true]
      rw [← shell Q ok 0,
        C682.NestedEnvelope.target_zero Q (Common.observeTy d ArrowShape.weak) .bottom rowEmpty rowEmpty,
        C682.NestedEnvelope.target_zero Q .bottom .bottom rowEmpty rowEmpty]
    | succ r =>
      simp only [snapshot,Nat.succ_ne_zero,or_self,ite_false,Bool.and_eq_true]
      rw [← shell Q ok (r+1),← EmptyDomainDecision.branch_exact Q ok d r]
      rw [C681.ResultView.target_full Q (Common.observeTy d ArrowShape.weak) .bottom rowEmpty rowEmpty r,
        C681.ResultView.target_full Q .bottom .bottom rowEmpty rowEmpty r]
      constructor
      · rintro ⟨one,choose,two⟩
        refine ⟨⟨one,?_,two⟩,choose⟩
        obtain ⟨C,mem,h⟩ := choose
        refine ⟨C,mem,fun t mt => ?_⟩
        apply (producerLeAt_iff_probe _ _ _).mpr
        intro e o _
        exact CommonFinite.probeAt_bottom _ _
      · rintro ⟨⟨one,_,two⟩,choose⟩
        exact ⟨one,choose,two⟩

end Yulang.I143.C685.DeliverDecision
