import Std

/-!
Effect visibility for a fixed, pure decision tree. The next question may
depend on every previous answer. The transcript records answers in order,
including repeated questions. This model assumes a stable oracle and a
fixed tree. It does not establish that the compiler exposes every read
or that captured values and control targets cannot escape.
-/
namespace Yuami.Reads

inductive Tree (Q A P : Type) where
  | done (payload : P)
  | ask (query : Q) (next : A → Tree Q A P)

variable {Q A P : Type}

def run (oracle : Q → A) : Tree Q A P → List (Q × A) × P
  | .done p => ([], p)
  | .ask q next =>
    let a := oracle q
    let rest := run oracle (next a)
    ((q, a) :: rest.1, rest.2)

def Matches (oracle : Q → A) (log : List (Q × A)) : Prop :=
  ∀ pair ∈ log, oracle pair.1 = pair.2

theorem replay (old new : Q → A) (t : Tree Q A P)
    (h : Matches new (run old t).1) : run new t = run old t := by
  induction t with
  | done => rfl
  | ask q next ih =>
    simp only [Matches, run, List.forall_mem_cons] at h
    simp only [run, h.1, ih (old q) h.2]

theorem recorded (oracle : Q → A) (t : Tree Q A P) :
    Matches oracle (run oracle t).1 := by
  induction t with
  | done => simp [Matches, run]
  | ask q next ih =>
    simp only [Matches, run, List.forall_mem_cons]
    exact ⟨trivial, ih (oracle q)⟩

theorem replay_iff (old new : Q → A) (t : Tree Q A P) :
    run new t = run old t ↔ Matches new (run old t).1 := by
  refine ⟨fun eq => ?_, replay old new t⟩
  rw [← eq]
  exact recorded new t

-- A visible inner handler chooses query 1, otherwise query 2.
private def choose : Tree Nat Bool Bool :=
  .ask 0 fun inner => .ask (if inner then 1 else 2) Tree.done

private def old (q : Nat) : Bool := decide (q ≤ 1)

example : run old choose = ([(0, true), (1, true)], true) := by decide +kernel
example : run (fun _ => true) choose = run old choose := by decide +kernel
example : run (fun q => decide (q = 0)) choose ≠ run old choose := by decide +kernel

-- A changed branch can return the same payload with a different transcript.
example : run (fun q => decide (q ≠ 0)) choose =
    ([(0, false), (2, true)], true) := by decide +kernel

#print axioms replay
#print axioms recorded
#print axioms replay_iff

end Yuami.Reads

/-!
The address experiment compares each occurrence using the owner of that
instruction. Can the resulting finite list of old/new addresses be
represented by one partial map in each direction? This ignores addresses
never mentioned, lifetimes, and any other side effects of the instructions.
-/
namespace Yuami.Addresses

abbrev Uses := List (Nat × Nat)

def Stable (xs : Uses) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 ↔ x.2 = y.2

def lookup (src dst : Nat × Nat → Nat) (i : Nat) : Uses → Option Nat
  | [] => none
  | x :: xs => if src x = i then some (dst x) else lookup src dst i xs

theorem lookup_of_mem (src dst : Nat × Nat → Nat) (xs : Uses)
    (consistent : ∀ x ∈ xs, ∀ y ∈ xs, src x = src y → dst x = dst y)
    (y : Nat × Nat) (hy : y ∈ xs) :
    lookup src dst (src y) xs = some (dst y) := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    rw [lookup]
    split
    · rename_i eq
      exact congrArg some (consistent x List.mem_cons_self y hy eq)
    · rename_i ne
      apply ih
      · intro a ha b hb
        exact consistent a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
      · rcases List.mem_cons.mp hy with e | h
        · exact False.elim (ne (congrArg src e.symm))
        · exact h

theorem stable_iff (xs : Uses) :
    Stable xs ↔
      ∀ x ∈ xs, lookup Prod.fst Prod.snd x.1 xs = some x.2 ∧
        lookup Prod.snd Prod.fst x.2 xs = some x.1 := by
  constructor
  · intro h x hx
    exact ⟨lookup_of_mem _ _ xs (fun a ha b hb => (h a ha b hb).mp) x hx,
           lookup_of_mem _ _ xs (fun a ha b hb => (h a ha b hb).mpr) x hx⟩
  · intro h x hx y hy
    constructor
    · intro eq
      have e := (h x hx).1
      rw [eq, (h y hy).1] at e
      exact (Option.some.inj e).symm
    · intro eq
      have e := (h x hx).2
      rw [eq, (h y hy).2] at e
      exact (Option.some.inj e).symm

example : ¬ Stable [(3, 8), (3, 9)] := by
  intro h
  have eq : (8 : Nat) = 9 := (h (3, 8) (by simp) (3, 9) (by simp)).mp rfl
  contradiction

example : ¬ Stable [(3, 8), (4, 8)] := by
  intro h
  have eq : (3 : Nat) = 4 := (h (3, 8) (by simp) (4, 8) (by simp)).mpr rfl
  contradiction

#print axioms lookup_of_mem
#print axioms stable_iff

end Yuami.Addresses
