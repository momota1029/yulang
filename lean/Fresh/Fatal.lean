import Fresh.ShallowFold
import Fresh.RefField
import Yulang.NominalListIndex

/-! Fatal termination is a machine outcome. Only a normal value can be
    supplied to a source continuation or to a handler's value arm.
    The carrier below is internal and never exposed as a Yulang result. -/
namespace Fresh.Effect.Fatal
open Yulang.NominalListViews
variable {n : Nat} {α β : Type}

abbrev Run (n : Nat) (α : Type) := Trace n (Except String α)

def stop (msg : String) : Run n α := .ret (.error msg)
def value (x : α) : Run n α := .ret (.ok x)

def thenDo (k : α → Run n β) : Except String α → Run n β
  | .error msg => stop msg
  | .ok x => k x

def bind (t : Run n α) (k : α → Run n β) := t.bind (thenDo k)

def handle (o : Mark n) (test : Nat → Bool) (normal : α → Run n β)
    (arm : Nat → (Nat → Run n α) → Run n β) (t : Run n α) :=
  t.handle o test (thenDo normal) arm

def wrap (o : Mark n) (t : Run n α) : Run n (Except Nat α) :=
  handle o (fun _ => true) (fun x => value (.ok x)) (fun p _ => value (.error p)) t

theorem no_continuation (msg) (k : α → Run n β) : bind (stop msg) k = stop msg := rfl

theorem no_handler (msg) (o : Mark n) (test) (normal : α → Run n β) (arm) :
    handle o test normal arm (stop msg) = stop msg := rfl

theorem no_wrap (msg) (o : Mark n) :
    wrap o (stop (α := α) msg) = stop msg := rfl

theorem no_effect (msg) (row : Row n) (normal : α → Prop) :
    (stop (α := α) msg).Fits row (Except.casesOn · (fun _ => True) normal) := trivial

def require (msg : String) : Option α → Run n α
  | none => stop msg
  | some x => value x

def index (msg : String) (xs : List α) (i : Int) : Run n α :=
  require msg (integerIndex xs i)

theorem index_exact (msg) (xs : List α) (i : Int) (v) :
    index (n := n) msg xs i = value v ↔
      ∃ j, i = Int.ofNat j ∧ At xs j v := by
  rw [← integerIndex_exact]
  cases h : integerIndex xs i <;> simp [index,h,require,value,stop]

theorem index_stop (msg) (xs : List α) (i : Int) :
    index (n := n) msg xs i = stop msg ↔ ¬ ValidIndex xs i := by
  rw [← integerIndex_none_iff]
  cases h : integerIndex xs i <;> simp [index,h,require,value,stop]

theorem index_pure (msg) (xs : List α) (i : Int) :
    (index (n := n) msg xs i).Fits (fun _ => False) (fun _ => True) := by
  unfold index
  cases integerIndex xs i <;> trivial

/-- Install the ordinary escape handler around a field call followed
    by a nonreturning expression of type never. -/
def read (exit : Mark n) (msg : String) (call : (Nat → Trace n Nat) → Trace n Nat) :
    Run n Nat :=
  handle exit (fun _ => true) value (fun x _ => value x)
    ((call (Fold.send exit)).bind (fun _ => stop msg))

theorem stored (load save exit : Mark n) (apart : load ≠ exit) (msg) :
    read exit msg (Fold.modify load save) =
      (Fold.read load save exit).bind value := by
  rw [Fold.read_exact _ _ _ apart]
  simp [read,handle,Fold.modify,Fold.send,Trace.bind,Trace.handle,apart]

theorem supplied (exit : Mark n) (msg x) (rest : Nat → Trace n Nat) :
    read exit msg (fun f => (f x).bind rest) = value x := by
  simp [read,handle,Fold.send,Trace.bind,Trace.handle]

/-- A field can contain multiple sequential invocations. Even its
    second invocation is unreachable once the first one returns early. -/
def invoke : List Nat → (Nat → Trace n Nat) → Trace n Nat
  | [], _ => .ret 0
  | x::xs, f => (f x).bind fun _ => invoke xs f

theorem ignored (exit : Mark n) (msg u) :
    read exit msg (fun _ => .ret u) = stop msg := rfl

theorem first (exit : Mark n) (msg xs) :
    read exit msg (invoke xs) = require msg xs.head? := by
  cases xs with
  | nil => rfl
  | cons x xs => exact supplied exit msg x _

theorem same_fault (exit : Mark n) (msg u) (xs : List α) (i) (bad : ¬ ValidIndex xs i)
    (k : α → Run n Nat) :
    read exit msg (fun _ => .ret u) = bind (index msg xs i) k := by
  rw [ignored,(index_stop ..).mpr bad,no_continuation]

open Branch.Ref in
theorem safe_field_can_stop (o : Mark n) (msg) :
    ∃ r : Reference n, (∀ d, r.Valid [o] d) ∧
      ∀ v, (get o r v).bind (require msg) = stop msg := by
  obtain ⟨r,valid,skip⟩ := valid_without_read o
  exact ⟨r,valid,fun v => by rw [skip]; rfl⟩

end Fresh.Effect.Fatal
