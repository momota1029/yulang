import Yulang.RegisterCalls

/-! A strict parameter is only visible via its converted binding.
    Observe the other slots, the result of the conversion and any
    independent captures. Failure never enters the body. -/
namespace ConvertedArgument
variable {α β γ : Type}

def call (slots : List α) (raw : Nat) (cast : Option α → Option β)
    (transfer : List α → List α) (body : List α → β → γ) : Option γ :=
  (cast slots[raw]?).map (body (transfer slots))

def visible (raw : Nat) (body : List α → β → γ) : Prop :=
  ∀ (a b : List α), (∀ i, raw ≠ i → a[i]? = b[i]?) → ∀ v, body a v = body b v

theorem move (slots : List α) (raw : Nat) (empty : α)
    (cast : Option α → Option β) (body : List α → β → γ)
    (bound : visible raw body) :
    call slots raw cast (fun s => s.set raw empty) body = call slots raw cast id body := by
  unfold call
  have same := bound (slots.set raw empty) slots
    (fun i h => Yulang.RegisterCalls.consume slots raw i empty h)
  rw [funext same]
  rfl

theorem inputs (raw : Nat) (read : List Nat) (fresh : ∀ i ∈ read, raw ≠ i)
    (f : List (Option α) → β → γ) :
    visible raw (fun slots => f (read.map (fun i => slots[i]?))) := by
  intro a b agree v
  have eq : read.map (fun i => a[i]?) = read.map (fun i => b[i]?) :=
    List.map_congr_left fun i h => agree i (fresh i h)
  exact congrArg (fun xs => f xs v) eq

#print axioms move
#print axioms inputs
end ConvertedArgument
