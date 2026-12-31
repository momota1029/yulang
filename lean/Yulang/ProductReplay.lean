import Yulang.ProductCheck

/-!
# Replaying private code at different argument and register addresses

A closed machine reads the formal inputs and its own scratch region.
Different inputs may be aliased, in either run. The only write targets
are private registers. Control can branch, loop, and exit with an error.
The result of a successful run is obtained by reading a fixed tree of
operands and preserving the tag of every leaf.

This statement compares two placements of one validated machine. It does
not prove closure of a Rust expansion, the translation to this machine,
or the validity of a tag recovered by inference.
-/
namespace Yulang.UnifiedInference.ProductReplay
open ProductCheck

variable {a n : Nat} {V E Tag : Type}

abbrev Ref (a n : Nat) := Fin a ⊕ Fin n
abbrev State (V : Type) := Nat → V

structure Layout (a n : Nat) where
  input : Fin a → Nat
  start : Nat
  earlier : ∀ i, input i < start

def Layout.atRef (l : Layout a n) : Ref a n → Nat
  | .inl i => l.input i
  | .inr j => l.start + j.val

def Layout.read (l : Layout a n) (s : State V) (r : Ref a n) := s (l.atRef r)

def Layout.store (l : Layout a n) (s : State V) (j : Fin n) (v : V) : State V :=
  fun k => if k = l.start + j.val then v else s k

theorem input_unchanged (l : Layout a n) (s : State V) (j : Fin n) (v : V) (k : Nat)
    (h : k < l.start) : l.store s j v k = s k := by
  exact ite_eq_right (by omega)

theorem store_read (l : Layout a n) (s : State V) (j : Fin n) (v : V) (r : Ref a n) :
    l.read (l.store s j v) r = if r = .inr j then v else l.read s r := by
  cases r with
  | inl i => simp [Layout.read, Layout.atRef, input_unchanged l s j v _ (l.earlier i)]
  | inr i => simp [Layout.read, Layout.atRef, Layout.store, Fin.ext_iff]

inductive Move (n : Nat) (V E : Type) where
  | jump (pc : Nat)
  | write (j : Fin n) (v : V) (pc : Nat)
  | stop
  | fail (e : E)

structure Body (a n : Nat) (V E Tag : Type) where
  step : Nat → (Ref a n → V) → Move n V E
  output : Tree (Tag × Ref a n)

def run (b : Body a n V E Tag) (l : Layout a n) :
    Nat → Nat → State V → Option (Except E (Tree (Tag × V)))
  | 0, _, _ => none
  | fuel+1, pc, s =>
    match b.step pc (l.read s) with
    | .jump next => run b l fuel next s
    | .write i v next => run b l fuel next (l.store s i v)
    | .stop => some (.ok (b.output.map (fun (tag, r) => (tag, l.read s r))))
    | .fail e => some (.error e)

theorem replay (b : Body a n V E Tag) (l r : Layout a n)
    (fuel pc : Nat) (s t : State V) (h : l.read s = r.read t) :
    run b l fuel pc s = run b r fuel pc t := by
  induction fuel generalizing pc s t with
  | zero => rfl
  | succ k ih =>
    rw [run, run, h]
    cases b.step pc (r.read t) with
    | jump next => exact ih next s t h
    | write j v next =>
      apply ih
      funext i
      rw [store_read, store_read, h]
    | stop | fail => rfl

theorem relocated (b : Body a n V E Tag) (l r : Layout a n)
    (fuel : Nat) (s t : State V)
    (inputs : ∀ i, s (l.input i) = t (r.input i))
    (initial : ∀ j : Fin n, s (l.start+j.val) = t (r.start+j.val)) :
    run b l fuel 0 s = run b r fuel 0 t := by
  apply replay
  funext ref
  cases ref with
  | inl i => exact inputs i
  | inr j => exact initial j

end Yulang.UnifiedInference.ProductReplay
