import Yulang.I143ScalarProbeGap684

/-! Weakest outer arrow shape; this is an observation lemma, not a new typing rule. -/
namespace Yulang.I143.C685.ArrowShape
open C681.Rectangles (T)
open Common (Row Ty rowLe rowEmpty)
open CommonFinite (Environment Observation ProbeAt ProbeStep MaskedProbeStep ProducerLeAt
  producerLeAt_iff_probe)
abbrev E := Environment Row
abbrev O := Observation Row
abbrev Step := E → (T → T → Prop) → List Nat → T → O → Prop

def rowAll : Row := fun _ => True

def weak : Ty := Common.arrow .bottom rowEmpty .top rowAll
def wide : Ty := Common.arrow .top rowEmpty .top rowAll

def atStep (r : Nat) (a b : T) : Prop :=
  match r with
  | 0 => True
  | r+1 => ∀ e o, ProbeAt rowLe r e b o → ProbeAt rowLe r e a o

theorem probe_eq (r : Nat) (e : E) (t : T) (o : O) :
    ProbeAt rowLe r e t o = MaskedProbeStep rowLe e (atStep r) [] t o := by
  cases r <;> rfl

theorem shape_stable (t : Ty) (e e' : E) (a b : T → T → Prop)
    (s d : Nat) (f g : CommonSyntax.State Row → T) (hidden : List Nat) :
    MaskedProbeStep rowLe e a hidden (t.evalAt s f) (.arrowResult .trivial) →
    MaskedProbeStep rowLe e' b hidden (t.evalAt d g) (.arrowResult .trivial) := by
  induction t generalizing hidden <;> simp_all [CommonSyntax.Layer.evalAt,MaskedProbeStep]
  case inter l h ihl ihh =>
    exact fun p => p.elim (fun m => Or.inl (ihl hidden m)) (fun m => Or.inr (ihh hidden m))
  case recordDefault => cases s <;> cases d <;> simp [MaskedProbeStep]

theorem argument_shape (t : Ty) (e e' : E) (a b : T → T → Prop)
    (s d : Nat) (f g : CommonSyntax.State Row → T) (hidden : List Nat) (k : Nat) :
    MaskedProbeStep rowLe e a hidden (t.evalAt s f) (.arrowArgument k) →
    MaskedProbeStep rowLe e' b hidden (t.evalAt d g) (.arrowResult .trivial) := by
  induction t generalizing hidden <;> simp_all [CommonSyntax.Layer.evalAt,MaskedProbeStep]
  case inter l h ihl ihh =>
    exact fun p => p.elim (fun m => Or.inl (ihl hidden m)) (fun m => Or.inr (ihh hidden m))
  case recordDefault => cases s <;> cases d <;> simp [MaskedProbeStep]

theorem arg_of_bottom (r : Nat) (a b : T) (seen : atStep r a .bottom) : atStep r a b := by
  cases r with
  | zero => trivial
  | succ r =>
    intro e o _
    apply seen e o
    rw [probe_eq]
    cases o <;> simp [MaskedProbeStep]

private theorem weakenStep (t : Ty) (s : Nat) (f : CommonSyntax.State Row → T)
    (e e' : E) (a : T → T → Prop) (hidden : List Nat) (B : T) (o : O)
    (bottom : ∀ v x, a v .bottom → a v x)
    (res : ∀ c z, MaskedProbeStep rowLe e' a [] B z → MaskedProbeStep rowLe e' a [] (f c) z)
    (has : MaskedProbeStep rowLe e a hidden (t.evalAt s f) (.arrowResult .trivial))
    (target : MaskedProbeStep rowLe e' a [] (.arrow .bottom rowEmpty B rowAll) o) :
    MaskedProbeStep rowLe e' a hidden (t.evalAt s f) o := by
  induction t generalizing hidden with
  | union l h ihl ihh =>
    cases o <;> simp only [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has target ⊢ <;>
      first | trivial | exact ⟨ihl hidden has.1,ihh hidden has.2⟩
  | inter l h ihl ihh =>
    cases o <;> simp only [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has target ⊢ <;>
      first | trivial | exact has.elim (fun m => Or.inl (ihl hidden m)) (fun m => Or.inr (ihh hidden m))
  | mask more q ih =>
    cases o <;> simp only [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has ⊢ <;>
      first | trivial | exact ih (hidden ++ more) has
  | arrow A ri R ro =>
    cases o <;> simp only [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has target ⊢ <;> try exact target
    · exact bottom _ _ target
    · exact res R _ target
    · exact Common.rowLe_trans target (Common.rowEmpty_le _)
    · exact fun q _ => target q trivial
  | recordDefault => cases s <;> simp [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has
  | bottom => cases o <;> simp [CommonSyntax.Layer.evalAt,MaskedProbeStep]
  | _ => simp [CommonSyntax.Layer.evalAt,MaskedProbeStep] at has

theorem weaken (t : Ty) (d r : Nat) (e : E)
    (has : ProbeAt rowLe r e (Common.observeTy d t) (.arrowResult .trivial)) :
    ProducerLeAt rowLe r (Common.observeTy d t) (Common.observeTy d weak) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e' o h
  rw [probe_eq] at has h ⊢
  change MaskedProbeStep rowLe e' (atStep r) [] (.arrow
    (CommonSyntax.observe (CommonSyntax.graph Row) d (.node .bottom)) rowEmpty
    (CommonSyntax.observe (CommonSyntax.graph Row) d (.node .top)) rowAll) o at h
  have b : CommonSyntax.observe (CommonSyntax.graph Row) d (.node .bottom) = .bottom := by
    cases d <;> rfl
  rw [b] at h
  apply weakenStep t _ _ e e' (atStep r) [] _ o (arg_of_bottom r) _ has h
  intro c z seen
  cases d with
  | zero => exact seen
  | succ d =>
    cases z <;> simp [CommonSyntax.observe, CommonSyntax.graph, CommonSyntax.Layer.evalAt, MaskedProbeStep] at seen ⊢

end Yulang.I143.C685.ArrowShape
