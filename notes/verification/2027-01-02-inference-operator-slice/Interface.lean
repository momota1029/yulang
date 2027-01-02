import Std

/-!
One traversal uses stable vertex identities and an initially clear byte
per vertex. The shared leaves are marked before testing membership.
Only OR updates are allowed. The result concerns membership after any
prefix of visits, assuming the same modes, roots and successor relation.
It does not verify an implementation's traversal or choice of shared leaves.
-/
namespace Yuami.Interface

inductive Mode where
  | positive | negative | through
  deriving DecidableEq

inductive Flag where
  | seen (mode : Mode)
  | shared
  deriving DecidableEq

abbrev Word := BitVec 8

def mask : Flag → Word
  | .seen .positive => 1
  | .seen .negative => 2
  | .seen .through => 4
  | .shared => 8

def read (w : Word) (f : Flag) : Prop := w &&& mask f ≠ 0#8

theorem read_or (w : Word) (f q : Flag) :
    read (w ||| mask f) q ↔ q = f ∨ read w q := by
  have disjoint : (mask f &&& mask q) = 0#8 ↔ q ≠ f := by
    cases f <;> try (rename_i m; cases m)
    all_goals cases q <;> try (rename_i m; cases m)
    all_goals decide
  unfold read Ne
  rw [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff, disjoint]
  by_cases h : q = f <;> simp [h]

variable {V : Type}

section
variable [DecidableEq V]

def mark (table : V → Word) (e : V × Flag) : V → Word :=
  fun i => if i = e.1 then table i ||| mask e.2 else table i

/-- In particular a visit never marks a leaf as shared or suppresses
a visit in another mode. Duplicate events leave membership unchanged. -/
theorem replay (events : List (V × Flag)) (table : V → Word) (i : V) (q : Flag) :
    read (events.foldl mark table i) q ↔ (i, q) ∈ events ∨ read (table i) q := by
  induction events generalizing table with
  | nil => simp
  | cons event rest ih =>
    obtain ⟨j, f⟩ := event
    rw [List.foldl_cons, ih]
    by_cases e : i = j
    · simp [mark, e, read_or, or_left_comm, or_assoc]
    · simp [mark, e]

theorem fresh (events : List (V × Flag)) (i : V) (q : Flag) :
    read (events.foldl mark (fun _ => 0) i) q ↔ (i, q) ∈ events := by
  rw [replay]
  simp [read]

end

variable (edge : V × Mode → V × Mode → Prop)

inductive Visit : V × Mode → Prop where
  | root (i) : Visit (i, .positive)
  | step {x y} : Visit x → edge x y → Visit y

/-- Without arrows, neither positive nor predecessor-only visits can
enter negative mode. This premise still permits cycles in every mode. -/
theorem no_negative
    (only : ∀ x i, edge x (i, .negative) → x.2 = .negative)
    {x : V × Mode} (v : Visit edge x) : x.2 ≠ .negative := by
  induction v with
  | root => simp
  | @step x y _ e ih =>
    obtain ⟨i, mode⟩ := y
    intro neg
    change mode = .negative at neg
    subst mode
    exact ih (only x i e)

#print axioms read_or
#print axioms replay
#print axioms fresh
#print axioms no_negative
end Yuami.Interface
