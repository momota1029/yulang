import Yulang.ForwardedArguments

/-!
# Covariant products passed to one callback (§4.7, §6.5)

Consider a family of calls supplying products with the same required
fields. Keys may be paths to leaves of a nested product. Each boundary
has a fixed per-field acceptance condition in its own module. A whole
value conversion, a mutable field, or a relation between two fields
would need a different premise.

We characterize the intermediate bounds obtained by collecting arrivals
at each field. The execution equation uses the original argument pairs,
including their order and correlations. It covers a supplied callback
passed on unchanged. Layout discovery, graph extraction, choice of plan
and representation of a tagged value are outside this result.
-/
namespace Yulang.CallbackProducts

universe u v w
variable {I : Type u} {K : Type v} {V : K → Type w}

abbrev Row (V : K → Type w) := ∀ k, V k → Prop

def arrival (source : I → Row V) : Row V := fun k x => ∃ i, source i k x

def fits (source : I → Row V) (target : Row V) :=
  ∀ i k x, source i k x → target k x

def factors (source : I → Row V) (target : Row V) :=
  ∃ middle : Row V, fits source middle ∧ ∀ k x, middle k x → target k x

theorem least (source : I → Row V) (target : Row V) :
    fits source target ↔ ∀ k x, arrival source k x → target k x := by
  constructor
  · rintro h k x ⟨i, hi⟩
    exact h i k x hi
  · exact fun h i k x hx => h k x ⟨i, hx⟩

theorem factors_iff (source : I → Row V) (target : Row V) :
    factors source target ↔ fits source target := by
  constructor
  · rintro ⟨_, lower, upper⟩ i k x hx
    exact upper k x (lower i k x hx)
  · intro h
    exact ⟨arrival source, fun i _ _ hx => ⟨i, hx⟩, (least ..).mp h⟩

/-- The exact field bound is unique when it must preserve every test. -/
theorem unique (source : I → Row V) (middle : Row V)
    (h : ∀ target : Row V, fits source target ↔ ∀ k x, middle k x → target k x) :
    middle = arrival source := by
  funext k x
  apply propext
  exact ⟨(h _).mp (fun i _ _ hx => ⟨i, hx⟩) k x,
    (least ..).mp ((h middle).mpr fun _ _ a => a) k x⟩

/-- Every component is checked against the conversion chosen for that
component. A missing conversion at one occurrence cannot be made up
by a different member of the same field. -/
theorem accepted_iff {W : K → Type w} (source : I → Row V)
    (plan : ∀ k, V k → Option (W k)) (target : Row W) :
    factors source (fun k x => ∃ y, plan k x = some y ∧ target k y) ↔
    ∀ i k x, source i k x → ∃ y, plan k x = some y ∧ target k y :=
  factors_iff ..

open Directed Directed.Computation PureCasts CallbackArguments ForwardedArguments

variable {n : Nat} {Key Payload Response A B C D E F : Type w}

/-- Use the plan at the site where the callback was supplied, including
when the callback has travelled through an identity or a partial call. -/
theorem pairs (left : Plan n Key Payload Response B A)
    (right : Plan n Key Payload Response D C) (result : Plan n Key Payload Response E F)
    (f : Nat → A × C → Computation n Key Payload Response E) (out src : Nat)
    (r : Route (fun i g => g = f i) out src) (xs : List (B × D)) :
    ((Plan.arrow (.product left right) result).run (f out)).bind (fun g => collect g xs) =
      mapValue (List.map result.value)
        (collect (f src) (xs.map fun p => (left.value p.1, right.value p.2))) := by
  simpa only [Plan.value] using at_call (.product left right) result f out src r xs

namespace Replay

abbrev Edge := Nat × Nat

/-- Each row supplies one port in the same canonical field order.
Record the direct edges before any subsequent factoring at a child. -/
def check (rows : List (List Nat)) (fields : List Nat) (edges : List Edge) : Bool :=
  decide (∀ row ∈ rows, row.length = fields.length) &&
  decide (edges = rows.flatMap fun row => row.zip fields)

theorem exact_iff (rows : List (List Nat)) (fields : List Nat) (edges : List Edge) :
    check rows fields edges = true ↔
      (∀ row ∈ rows, row.length = fields.length) ∧
      edges = rows.flatMap fun row => row.zip fields := by
  simp [check]

theorem obligations {rows : List (List Nat)} {fields : List Nat} {edges : List Edge}
    (h : check rows fields edges = true) (P : Nat → Nat → Prop) :
    (∀ e ∈ edges, P e.1 e.2) ↔
      ∀ row ∈ rows, ∀ e ∈ row.zip fields, P e.1 e.2 := by
  rw [((exact_iff ..).mp h).2]
  simp only [List.mem_flatMap]
  constructor
  · exact fun all row hrow e he => all e ⟨row, hrow, he⟩
  · rintro each e ⟨row, hrow, he⟩
    exact each row hrow e he

end Replay

end Yulang.CallbackProducts
