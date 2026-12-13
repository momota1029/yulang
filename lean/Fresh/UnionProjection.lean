import Fresh.UnionInterval
import Fresh.MonoIndex

/-! Applying generalized intervals only needs exact finite unions and
    upper-bound tests. Neither the set of atoms nor the upper bound
    needs to be enumerable. -/
namespace Fresh.Interval.UnionFlow.Projection
open Fresh.Mono (Index)

structure Storage (α M U : Type) where
  get : M → α → Bool
  empty : M
  add : M → M → M
  permits : U → α → Bool
  fits : M → U → Bool
  absent : M → Bool
  empty_eq : ∀ a, get empty a = false
  add_eq : ∀ x y a, get (add x y) a = (get x a || get y a)
  fits_eq : ∀ x u, fits x u = true ↔ ∀ a, get x a = true → permits u a = true
  absent_eq : ∀ x, absent x = true ↔ ∀ a, get x a ≠ true

structure Cell (M U : Type) where
  param : Nat
  dest : Option Nat
  upper : U
  lower : M
  copy : Bool
  deriving Repr

variable {α M U : Type}

def result (j : Option Nat) (r : Env α) : Ty α :=
  match j with
  | none => never
  | some i => r i

namespace Storage
variable (s : Storage α M U)

def ty (x : M) : Ty α := fun a => s.get x a
def mask (out : Index M) (j : Nat) := (out.read j).getD s.empty
def Contains (out : Index M) (r : Env α) := ∀ j, Sub (s.ty (s.mask out j)) (r j)
def scheme (c : Cell M U) : Scheme α := ⟨s.get c.lower,s.permits c.upper,c.copy⟩

def gives (c : Cell M U) (xs : Nat → M) :=
  if c.copy then s.add c.lower (xs c.param) else c.lower

def Accepts (c : Cell M U) (xs : Nat → M) (r : Env α) :=
  (s.scheme c).Offers (s.ty (xs c.param)) (result c.dest r)

def check (c : Cell M U) (xs : Nat → M) :=
  s.fits (xs c.param) c.upper && (c.dest.isSome || s.absent (s.gives c xs))

def insert (c : Cell M U) (xs : Nat → M) (out : Index M) :=
  match c.dest with
  | none => out
  | some j => out.write j (s.add (s.gives c xs) (s.mask out j))

theorem add_result (t : Index M) (j : Nat) (v : M) (r : Env α) :
    s.Contains (t.write j (s.add v (s.mask t j))) r ↔ s.Contains t r ∧ Sub (s.ty v) (r j) := by
  have changed (a) : s.ty (s.mask (t.write j (s.add v (s.mask t j))) j) a ↔
      s.ty (s.mask t j) a ∨ s.ty v a := by
    simp [mask,ty,s.add_eq,or_comm]
  constructor
  · intro h
    refine ⟨fun i a m => ?_,fun a m => h j a ((changed a).mpr (.inr m))⟩
    by_cases e : i = j
    · subst i; exact h j a ((changed a).mpr (.inl m))
    · exact h i a (by simpa [mask,e] using m)
  · rintro ⟨left,right⟩ i a m
    by_cases e : i = j
    · subst i; exact ((changed a).mp m).elim (left j a) (right a)
    · exact left i a (by simpa [mask,e] using m)

theorem accepts_eq (c : Cell M U) (xs r) :
    s.Accepts c xs r ↔ s.fits (xs c.param) c.upper = true ∧
      Sub (s.ty (s.gives c xs)) (result c.dest r) := by
  simp only [Accepts,scheme,Scheme.Offers,gives,s.fits_eq,ty]
  apply and_congr_right'
  cases c.copy with
  | false => simp [Sub,ty]
  | true =>
    simp only [↓reduceIte,Sub,ty,s.add_eq,Bool.or_eq_true,true_implies]
    exact ⟨fun ⟨a,b⟩ i h => h.elim (a i) (b i),fun h =>
      ⟨fun i a => h i (.inl a),fun i a => h i (.inr a)⟩⟩

theorem step (c : Cell M U) (xs out r) :
    s.check c xs = true ∧ s.Contains (s.insert c xs out) r ↔
      s.Accepts c xs r ∧ s.Contains out r := by
  rw [s.accepts_eq]
  cases e : c.dest <;>
    simp [check,insert,e,result,s.add_result,s.absent_eq,ty,Sub,never,and_left_comm,and_comm]

end Storage
end Fresh.Interval.UnionFlow.Projection
