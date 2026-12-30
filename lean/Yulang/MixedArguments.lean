import Yulang.Roles

/-!
# Fixed and shared type arguments of a child field (§4.2, §4.4)

The child head and its argument order have been resolved. Each argument
either selects a parent parameter or is a closed first-order term. For
example, the arguments of `Child 'a int` select the slot of `'a` and
supply the nullary head of `int`. A fixed term occupies no parent slot.
The model assumes kind and arity checking, alias expansion and nominal
name resolution. It does not extract the declaration from Rust.
-/
namespace Yulang.MixedArguments

open Roles (Subst Term substArgs argsBound)

variable {n : Nat}

inductive Argument (n : Nat) where
  | slot (i : Fin n)
  | fixed (t : Term) (closed : t.bound = 0)

def argument (parent : Fin n → Term) : Argument n → Term
  | .slot i => parent i
  | .fixed t _ => t

def child (head : Nat) (args : List (Argument n)) (parent : Fin n → Term) : Term :=
  .app head (args.map (argument parent))

mutual
  private theorem fixed_term (t : Term) (h : t.bound = 0) (σ : Subst) :
      t.subst σ = t := by
    cases t with
    | var i => simp [Term.bound] at h
    | app k ts => exact congrArg (Term.app k) (fixed_args ts h σ)

  private theorem fixed_args (ts : List Term) (h : argsBound ts = 0) (σ : Subst) :
      substArgs σ ts = ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [argsBound, Nat.max_eq_zero_iff] at h
      rw [substArgs, fixed_term t h.1 σ, fixed_args ts h.2 σ]
end

/-- Opening a parent first has exactly the same result as opening the
child after projection, in the written order including repetitions. -/
theorem specialize (head : Nat) (args : List (Argument n))
    (parent : Fin n → Term) (σ : Subst) :
    (child head args parent).subst σ = child head args (fun i => (parent i).subst σ) := by
  simp only [child, Term.subst, Term.app.injEq, true_and]
  induction args with
  | nil => rfl
  | cons a args ih =>
    simp only [List.map_cons, substArgs, ih, List.cons.injEq, and_true]
    cases a with
    | slot i => rfl
    | fixed t h => exact fixed_term t h σ

/-- Exactly the referenced slots can affect this child's type. -/
theorem child_eq_iff (head : Nat) (args : List (Argument n)) (p q : Fin n → Term) :
    child head args p = child head args q ↔ ∀ i, .slot i ∈ args → p i = q i := by
  simp only [child, Term.app.injEq, true_and, List.map_inj_left]
  constructor
  · exact fun h i hi => h (.slot i) hi
  · intro h a ha
    cases a with
    | slot i => exact h i ha
    | fixed => rfl

/-- Each parent slot must satisfy its own obligations and all child
positions that refer to it with one witness. Every fixed position is
checked independently. The per-position predicates can express different
variance requirements. This factorization assumes no cross-slot predicate. -/
theorem feasible_iff (args : List (Argument n)) (own : Fin n → Term → Prop)
    (check : Fin args.length → Term → Prop) :
    (∃ p : Fin n → Term, (∀ i, own i (p i)) ∧
        ∀ j, check j (argument p (args.get j))) ↔
    (∀ j t h, args.get j = .fixed t h → check j t) ∧
    ∀ i, ∃ t, own i t ∧ ∀ j, args.get j = .slot i → check j t := by
  constructor
  · rintro ⟨p, parent, children⟩
    constructor
    · intro j t h eq
      simpa only [eq, argument] using children j
    · intro i
      refine ⟨p i, parent i, ?_⟩
      intro j eq
      simpa only [eq, argument] using children j
  · rintro ⟨fixed, slots⟩
    obtain ⟨p, hp⟩ := Classical.axiomOfChoice slots
    refine ⟨p, fun i => (hp i).1, ?_⟩
    intro j
    cases eq : args.get j with
    | slot i => exact (hp i).2 j eq
    | fixed t h => exact fixed j t h eq

end Yulang.MixedArguments
