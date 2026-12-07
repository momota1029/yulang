import Yulang.I143RowWidth685

namespace Yulang.I143.C685.HeadDecision
open Common (Row rowLe)
open CommonFinite (ProbeAt MaskedProbeStep)
open ArrowShape (E O probe_eq)
open C681.Rectangles (T)
open ProducerContextual (Head)

def heads : T → List Head
  | .union a b | .inter a b => heads a ++ heads b
  | .mask _ a => heads a
  | .base b => [.base b]
  | .pair .. => [.pair]
  | .variant l _ => [.variant l]
  | .emptyRecord | .exactEmpty | .record .. | .recordDefault .. => [.records]
  | .arrow .. => [.arrow]
  | .bottom | .top => []

def eval (f : Head → Bool) : T → Bool
  | .union a b => eval f a && eval f b
  | .inter a b => eval f a || eval f b
  | .mask _ a => eval f a
  | .base b => f (.base b)
  | .pair .. => f .pair
  | .variant l _ => f (.variant l)
  | .emptyRecord | .exactEmpty | .record .. | .recordDefault .. => f .records
  | .arrow .. => f .arrow
  | .bottom => true
  | .top => false

def without (t : T) : Bool := eval (fun h => decide (h ≠ .arrow)) t
def onlyArrow (t : T) : Bool := eval (fun h => decide (h = .arrow)) t

theorem eval_ext (f g : Head → Bool) (t : T) (same : ∀ h ∈ heads t, f h = g h) :
    eval f t = eval g t := by
  induction t <;>
    simp only [heads,eval,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq] at same ⊢ <;>
    simp_all

theorem eval_mono (f g : Head → Bool) (t : T)
    (same : ∀ h ∈ heads t, f h = true → g h = true) :
    eval f t = true → eval g t = true := by
  induction t <;>
    simp only [heads,eval,List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq,
      Bool.and_eq_true,Bool.or_eq_true] at same ⊢ <;> simp_all

private theorem full_role (t : T) (e : E) (a : T → T → Prop) (m : List Nat) (k : Nat) :
    MaskedProbeStep rowLe e a m t (.role k) ↔
      eval (fun h => decide (h ∈ e.roles k)) t = true := by
  induction t generalizing m <;> simp_all [eval,MaskedProbeStep,Bool.and_eq_true,Bool.or_eq_true]

theorem role (t : T) (e : E) (r k : Nat) :
    ProbeAt rowLe r e t (.role k) ↔ eval (fun h => decide (h ∈ e.roles k)) t = true := by
  rw [probe_eq]
  exact full_role t e _ [] k

private theorem full_shape (t : T) (e : E) (a : T → T → Prop) (m : List Nat) :
    MaskedProbeStep rowLe e a m t (.arrowResult .trivial) ↔ onlyArrow t = true := by
  induction t generalizing m <;>
    simp_all [onlyArrow,eval,MaskedProbeStep,Bool.and_eq_true,Bool.or_eq_true]

theorem shape (t : T) (e : E) (r : Nat) :
    ProbeAt rowLe r e t (.arrowResult .trivial) ↔ onlyArrow t = true := by
  rw [probe_eq]
  exact full_shape t e _ []

def roleEnv (t : T) : E :=
  ⟨fun _ => .top,fun _ => (heads t).filter (fun h => decide (h ≠ .arrow))⟩

theorem no_arrow_here (t : T) (k : Nat) : Head.arrow ∉ (roleEnv t).roles k := by simp [roleEnv]

theorem test_without (t : T) (r k : Nat) :
    ProbeAt rowLe r (roleEnv t) t (.role k) ↔ without t = true := by
  rw [role,without]
  have same (h : Head) (mem : h ∈ heads t) :
      decide (h ∈ (roleEnv t).roles k) = decide (h ≠ Head.arrow) := by
    simp [roleEnv,mem]
  rw [eval_ext _ _ _ same]

theorem role_needs_arrow (t : T) (e : E) (r k : Nat) (good : without t = false)
    (seen : ProbeAt rowLe r e t (.role k)) : Head.arrow ∈ e.roles k := by
  apply Classical.byContradiction
  intro absent
  have usable := (role t e r k).mp seen
  have pushed := eval_mono _ (fun h => decide (h ≠ .arrow)) t
    (fun h _ ok => decide_eq_true (fun eq => absent (eq ▸ of_decide_eq_true ok))) usable
  rw [← without,good] at pushed
  contradiction

def ordinary : O → Prop
  | .trivial | .role _ | .arrowArgument _ | .arrowResult _ | .arrowInputRow _ | .arrowOutputRow _ => False
  | _ => True

private theorem andBoth {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by simp [ha,hb]
private theorem orEither {a b : Bool} (h : a = true ∨ b = true) :
    (a || b) = true := by simpa using h

private theorem full_ordinary (t : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (kind : ordinary o) (q : MaskedProbeStep rowLe e a m t o) : without t = true := by
  induction t generalizing m with
  | union l r il ir =>
    cases o <;> simp only [ordinary,MaskedProbeStep] at kind q <;>
      first | contradiction | exact andBoth (il m q.1) (ir m q.2)
  | inter l r il ir =>
    cases o <;> simp only [ordinary,MaskedProbeStep] at kind q <;>
      first | contradiction | exact orEither (q.elim (fun h => Or.inl (il m h)) (fun h => Or.inr (ir m h)))
  | mask more t ih =>
    cases o <;> first | contradiction | exact ih (m ++ more) q
  | arrow | top => cases o <;> contradiction
  | _ => rfl

theorem ordinary_requires (t : T) (e : E) (r : Nat) (o : O)
    (kind : ordinary o) (q : ProbeAt rowLe r e t o) : without t = true := by
  rw [probe_eq] at q
  exact full_ordinary t e _ [] o kind q

private theorem full_arrow (t : T) (e : E) (a : T → T → Prop) (m : List Nat) (o : O)
    (kind : EmptyRows.arrowTest o) (q : MaskedProbeStep rowLe e a m t o) : onlyArrow t = true := by
  induction t generalizing m with
  | union l r il ir =>
    cases o <;> simp only [EmptyRows.arrowTest,MaskedProbeStep] at kind q <;>
      first | contradiction | exact andBoth (il m q.1) (ir m q.2)
  | inter l r il ir =>
    cases o <;> simp only [EmptyRows.arrowTest,MaskedProbeStep] at kind q <;>
      first | contradiction | exact orEither (q.elim (fun h => Or.inl (il m h)) (fun h => Or.inr (ir m h)))
  | mask more t ih =>
    cases o <;> first | contradiction | exact ih (m ++ more) q
  | bottom | arrow => rfl
  | _ => cases o <;> contradiction

theorem arrow_requires (t : T) (e : E) (r : Nat) (o : O)
    (kind : EmptyRows.arrowTest o) (q : ProbeAt rowLe r e t o) : onlyArrow t = true := by
  rw [probe_eq] at q
  exact full_arrow t e _ [] o kind q

end Yulang.I143.C685.HeadDecision
