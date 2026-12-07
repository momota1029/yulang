import Yulang.I143RowObservation686

namespace Yulang.I143.C686.RootExtrema
open Common (rowLe)
open CommonFinite (MaskedProbeStep ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E O probe_eq)
open C685.HeadDecision (heads eval)
open C685.DeliverDecision (bottomLike)

def hasRoot (D : T) : Bool := eval (fun _ => true) D

private theorem andTruth {a b : Bool} (x : a = true) (y : b = true) :
    (a && b) = true := by simp [x,y]
private theorem orTruth {a b : Bool} (x : a = true ∨ b = true) :
    (a || b) = true := by simpa using x

theorem probe_hasRoot (D : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (nontrivial : o ≠ .trivial) (h : MaskedProbeStep rowLe e a m D o) : hasRoot D = true := by
  induction D generalizing m with
  | union l r il ir =>
    cases o <;> simp only [MaskedProbeStep] at h <;>
      first | contradiction | exact andTruth (il m h.1) (ir m h.2)
  | inter l r il ir =>
    cases o <;> simp only [MaskedProbeStep] at h <;>
      first | contradiction | exact orTruth (h.elim (fun h => Or.inl (il m h)) (fun h => Or.inr (ir m h)))
  | mask m' t it => cases o <;> first | contradiction | exact it (m ++ m') h
  | top => cases o <;> contradiction
  | _ => rfl

theorem top_exact (D : T) (r : Nat) :
    ProducerLeAt rowLe r (.top : T) D ↔ hasRoot D = false := by
  constructor
  · intro compare
    cases test : hasRoot D
    · rfl
    · let e : E := ⟨fun _ => .top,fun _ => heads D⟩
      have same (h) (mem : h ∈ heads D) : decide (h ∈ e.roles 0) = true :=
        decide_eq_true mem
      have root := C685.HeadDecision.eval_ext (fun h => decide (h ∈ e.roles 0)) (fun _ => true) D same
      have seen : ProbeAt rowLe r e D (.role 0) := (C685.HeadDecision.role D e r 0).mpr (root.trans test)
      have impossible := (producerLeAt_iff_probe _ _ _).mp compare e _ seen
      rw [probe_eq] at impossible
      contradiction
  · intro no
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    by_cases h : o = .trivial
    · subst o
      exact CommonFinite.probeAt_trivial _ _
    · rw [probe_eq] at seen
      have bad := probe_hasRoot D e _ [] o h seen
      simp [no] at bad

private theorem impossible_iff (D : T) (e : E) (a : T → T → Prop) (m : List Nat) :
    MaskedProbeStep rowLe e a m D .impossible ↔ bottomLike D = true := by
  induction D generalizing m <;> simp_all [bottomLike,MaskedProbeStep,Bool.and_eq_true,Bool.or_eq_true]

private theorem bottom_sees (D : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (b : bottomLike D = true) : MaskedProbeStep rowLe e a m D o := by
  induction D generalizing m with
  | union l r il ir =>
    simp only [bottomLike,Bool.and_eq_true] at b
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact ⟨il m b.1,ir m b.2⟩
  | inter l r il ir =>
    simp only [bottomLike,Bool.or_eq_true] at b
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact b.elim (fun h => Or.inl (il m h)) (fun h => Or.inr (ir m h))
  | mask m' t it => cases o <;> first | trivial | exact it (m ++ m') b
  | bottom => cases o <;> trivial
  | _ => contradiction

theorem bottom_exact (D : T) (r : Nat) :
    ProducerLeAt rowLe r D (.bottom : T) ↔ bottomLike D = true := by
  constructor
  · intro cmp
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    have tested := (producerLeAt_iff_probe _ _ _).mp cmp e .impossible (CommonFinite.probeAt_bottom _ _)
    rw [probe_eq] at tested
    exact (impossible_iff D e _ []).mp tested
  · intro h
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o _
    rw [probe_eq]
    exact bottom_sees D e _ [] o h

end Yulang.I143.C686.RootExtrema
