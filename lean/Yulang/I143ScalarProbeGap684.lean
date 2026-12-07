import Yulang.I143ConflictRankZero684

namespace Yulang.I143.C684.ScalarProbeGap
open C681.Rectangles (T)
open Common (rowLe rowEmpty)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)

private theorem shape (t : T) (e e' : CommonFinite.Environment Common.Row)
    (a b : T → T → Prop) (hidden : List Nat) (k : Nat) :
    MaskedProbeStep rowLe e a hidden t (.arrowArgument k) →
      MaskedProbeStep rowLe e' b hidden t (.arrowResult .trivial) := by
  induction t generalizing hidden <;> simp_all [MaskedProbeStep]
  case inter l h ihl ihh => exact fun p => p.elim (fun m => Or.inl (ihl hidden m)) (fun m => Or.inr (ihh hidden m))

theorem scalar_gap (r : Nat) (e : CommonFinite.Environment Common.Row)
    (k : Nat) (s : Yulang.Inference.Base) (scalar : e.types k = .base s) (x y : T) :
    ¬ ProbeAt rowLe (r+1) e (.union x (.arrow x rowEmpty y rowEmpty)) (.arrowArgument k) := by
  intro both
  change MaskedProbeStep rowLe e _ [] x (.arrowArgument k) ∧
    (∀ e' o, ProbeAt rowLe r e' x o → ProbeAt rowLe r e' (e.types k) o) at both
  have seen : ProbeAt rowLe r e x (.arrowResult .trivial) := by
    cases r with
    | zero => exact shape x e e _ _ [] k both.1
    | succ r => exact shape x e e _ _ [] k both.1
  have bad := both.2 e (.arrowResult .trivial) seen
  rw [scalar] at bad
  cases r <;> simp [ProbeAt,ProbeStep,MaskedProbeStep] at bad

theorem bottom_candidate_admits (r : Nat) (e : CommonFinite.Environment Common.Row) (k : Nat) :
    ProbeAt rowLe (r+1) e (.arrow .top rowEmpty .bottom rowEmpty) (.arrowArgument k) := by
  change ∀ e' o, ProbeAt rowLe r e' (.top : T) o → ProbeAt rowLe r e' (e.types k) o
  intro e' o h
  cases o <;> cases r <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem shape_at_layer (t : Common.Ty)
    (e e' : CommonFinite.Environment Common.Row)
    (a b : T → T → Prop) (s d : Nat)
    (f g : CommonSyntax.State Common.Row → T) (hidden : List Nat) (k : Nat) :
    MaskedProbeStep rowLe e a hidden (t.evalAt s f) (.arrowArgument k) →
      MaskedProbeStep rowLe e' b hidden (t.evalAt d g) (.arrowResult .trivial) := by
  induction t generalizing hidden <;> simp_all [CommonSyntax.Layer.evalAt,MaskedProbeStep]
  case inter l h ihl ihh =>
    exact fun p => p.elim (fun m => Or.inl (ihl hidden m)) (fun m => Or.inr (ihh hidden m))
  case recordDefault => cases s <;> cases d <;> simp [MaskedProbeStep]

/-- Positive ranks see the non-attainment at every depth at least two. -/
theorem separated (d r : Nat) (v : Fin 2 → Common.Ty) :
    ¬ CommonFinite.ProducerLeAt rowLe (r+1)
        (Common.observeTy (d+2) (ConflictTag.family v))
        (Common.observeTy (d+2) ConflictRankZero.lower) := by
  intro h
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .base .bool,fun _ => []⟩
  have seen := (CommonFinite.producerLeAt_iff_probe _ _ _).mp h e
    (.arrowArgument 0) (bottom_candidate_admits r e 0)
  change MaskedProbeStep rowLe e _ [] (Common.observeTy (d+2) (v 0)) (.arrowArgument 0) ∧
    (∀ e' o, ProbeAt rowLe r e' (Common.observeTy (d+1) (v 0)) o →
      ProbeAt rowLe r e' (e.types 0) o) at seen
  have shp : ProbeAt rowLe r e (Common.observeTy (d+1) (v 0)) (.arrowResult .trivial) := by
    cases r with
    | zero => exact shape_at_layer (v 0) e e _ _ _ _ _ _ [] 0 seen.1
    | succ r => exact shape_at_layer (v 0) e e _ _ _ _ _ _ [] 0 seen.1
  have bad := seen.2 e (.arrowResult .trivial) shp
  cases r <;> simp [e,ProbeAt,ProbeStep,MaskedProbeStep] at bad

/-- The candidate is a lower bound, but no assignment attains it. -/
theorem lower_not_attained (v : Fin 2 → Common.Ty) :
    ¬ Common.Subtype (ConflictTag.family v) ConflictRankZero.lower :=
  fun h => separated 0 0 v (h 2 1)

end Yulang.I143.C684.ScalarProbeGap
