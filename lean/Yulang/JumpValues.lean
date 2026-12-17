import Yulang.JumpTyping

/-!
# Frame-local interpretation of stack certificates

The stack below the current frame is arbitrary. A slot load counts up
from the base and therefore never consumes any part of the caller's
prefix. The representation relation is exact even for empty masks.
-/
namespace Yulang.Jump.VM.Typing
open Fresh (Base)
open Fresh.Interval.UnionFlow (Value Outcome)

inductive Fits (outer : Array Value) : Array Value → Stack → Prop
  | nil : Fits outer outer []
  | push {vs s} {x : Value} {m} : Fits outer vs s → x.kind ∈ m → Fits outer (vs.push x) (m::s)

def Cells (δ : Env) (xs : Array Value) :=
  ∀ (i : Nat) m, δ.cells[i]? = some m → ∃ x : Value, xs[i]? = some x ∧ x.kind ∈ m

variable {δ : Env} {p : Proc} {outer vs cells : Array Value} {s t : Stack} {i : Nat} {m : Mask}

theorem Fits.size (h : Fits outer vs s) : vs.size = outer.size + s.length := by
  induction h with
  | nil => simp
  | push _ _ ih => simp [ih,Nat.add_assoc]

theorem Fits.restore (h : Fits outer vs s) : vs.extract 0 outer.size = outer := by
  induction h with
  | nil => simp
  | @push xs s x _ prior _ ih =>
    rw [Array.extract_push]; simp [prior.size,ih]

theorem Fits.weaken (h : Fits outer vs s) (subtype : fits s t = true) : Fits outer vs t := by
  induction h generalizing t with
  | nil => cases t with
    | nil => exact .nil
    | cons => contradiction
  | push _ h ih =>
    cases t with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨sub,more⟩ := Bool.and_eq_true_iff.mp subtype
      exact .push (ih more) (sub_mem sub h)

theorem Fits.slot_read (h : Fits outer vs s) (a : slot i s = some m) :
    i < s.length ∧ ∃ x, vs[outer.size+i]? = some x ∧ x.kind ∈ m := by
  induction h with
  | nil => contradiction
  | @push xs s x k prior hx ih =>
    rw [slot] at a
    split at a
    · rename_i eq
      cases a
      exact ⟨by simp [eq],x,by rw [Array.getElem?_push]; simp [prior.size,eq],hx⟩
    · obtain ⟨bound,v,e,hv⟩ := ih a
      have ne : outer.size+i ≠ xs.size := by rw [prior.size]; omega
      exact ⟨by simpa using Nat.lt_succ_of_lt bound,v,by simpa [Array.getElem?_push,ne] using e,hv⟩

theorem readable (env : Cells δ cells) (h : Fits outer vs s) {src}
    (a : access δ s src = some m) :
    ∃ x, read cells vs outer.size src = some x ∧ x.kind ∈ m := by
  cases src with
  | literal v => cases a; exact ⟨v,rfl,by simp⟩
  | «local» => exact (h.slot_read a).2
  | cell => exact env _ _ a

def Typed (δ : Env) (p : Proc) (i : Nat) (outer vs : Array Value) : Prop :=
  ∃ s, Marked δ p i s ∧ Fits outer vs s

theorem typed (allowed : accepts (propose δ p) i t = true) (h : Fits outer vs t) :
    Typed δ p i outer vs := by
  unfold accepts at allowed
  split at allowed
  · exact ⟨_,‹_›,h.weaken allowed⟩
  contradiction

theorem initial (ok : check δ = true) (live : Enabled δ p)
    (outer : Array Value) (v : Value) (arg : v.kind = p.input) :
    Typed δ p 0 outer (outer.push v) := by
  have valid := validated ok live
  simp only [validate,Bool.and_eq_true] at valid
  exact typed valid.1.2 (.push .nil (by simp [arg]))

theorem binary {x y : Value} {m n : Mask} {op : Binary}
    (left : x.kind ∈ m) (right : y.kind ∈ n)
    (a : need m (domain op) = true) (b : need n (domain op) = true) :
    (op.eval x y).Safe (fun k => k ∈ [range op]) := by
  have hx := List.all_eq_true.mp a x.kind left
  have hy := List.all_eq_true.mp b y.kind right
  cases op with
  | prim f => exact Fresh.Interval.UnionFlow.binary_safe hx hy (by simp [range])
  | _ =>
    cases x <;> first | contradiction | skip
    all_goals cases y <;> first | contradiction | simp [Binary.eval,range,Outcome.Safe,Value.kind]

end Yulang.Jump.VM.Typing
