import Std

/-!
# Path copying for lexical ports

Ranks stand for a finite set of spellings in their byte order. Each page
denotes a function on all ranks. A parent restricts a child's observations to
its interval. An empty page need not lose the interval. The table ownership
argument is independent of the order index (see ForkedNames).
-/
namespace Yulang.UnifiedInference.LexicalPorts

abbrev Env := Nat → Option Nat

def write (e : Env) (k : Nat) (v : Option Nat) : Env :=
  fun q => if q = k then v else e q

def lookup : List (Nat × Nat) → Env
  | [] => fun _ => none
  | (k, v) :: xs => write (lookup xs) k (some v)

/-- The result is independent of the order of distinct names within a leaf. -/
theorem commute (e : Env) {k j : Nat} (ne : k ≠ j) (v w : Option Nat) :
    write (write e k v) j w = write (write e j w) k v := by
  funext q
  unfold write
  split <;> split <;> simp_all

theorem erase (xs : List (Nat × Nat)) (k : Nat) :
    lookup (xs.filter fun p => p.1 != k) = write (lookup xs) k none := by
  induction xs with
  | nil => funext q; simp [lookup, write]
  | cons pair xs ih =>
    rcases pair with ⟨j,v⟩
    by_cases h : j = k
    · subst j
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, lookup]
      funext q
      by_cases hq : q = k <;> simp [write, hq]
    · simp only [List.filter_cons, bne_iff_ne, ite_eq_left h, lookup, ih]
      exact commute _ (Ne.symm h) _ _

def route (p : Nat) (l r : Env) : Env := fun q => if q < p then l q else r q

def page (first : Env) : List (Nat × Env) → Env
  | [] => first
  | (p, next) :: rest => route p first (page next rest)

/-- Promote the boundary of two pages. No assumption on the internal
shape of a child is needed. Its position in the order is essential. -/
theorem promote (first : Env) (xs : List (Nat × Env)) (p : Nat) (next : Env)
    (ys : List (Nat × Env)) (le : ∀ x ∈ xs, x.1 ≤ p) :
    page first (xs ++ (p, next) :: ys) = route p (page first xs) (page next ys) := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,e⟩
    have hj : j ≤ p := le _ List.mem_cons_self
    simp only [List.cons_append, page, ih e (fun a ha => le a (List.mem_cons_of_mem _ ha))]
    funext q
    unfold route
    split <;> split <;> first | rfl | omega

theorem bisect (left right : List (Nat × Nat)) (p : Nat)
    (lt : ∀ x ∈ left, x.1 < p) (ge : ∀ x ∈ right, p ≤ x.1) :
    lookup (left ++ right) = route p (lookup left) (lookup right) := by
  induction left with
  | nil =>
    funext q
    simp only [List.nil_append, route, lookup]
    split
    · rename_i h
      induction right with
      | nil => rfl
      | cons x xs ih =>
        rcases x with ⟨k,v⟩
        have hk : p ≤ k := ge _ List.mem_cons_self
        simp [lookup, write, show q ≠ k by omega, ih (fun a ha => ge a (List.mem_cons_of_mem _ ha))]
    · rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    have hk : k < p := lt _ List.mem_cons_self
    simp only [List.cons_append, lookup, ih (fun a ha => lt a (List.mem_cons_of_mem _ ha))]
    funext q
    by_cases hq : q = k
    · subst q; simp [write, route, hk]
    · by_cases hn : q < p <;> simp [write, route, hq, hn]

/-- A path records every comparison that led to the edited page. -/
inductive Path (k : Nat) : (Env → Env) → Prop where
  | root : Path k id
  | left {ctx : Env → Env} {p} (r : Env) : k < p → Path k ctx →
      Path k (fun e => route p (ctx e) r)
  | right {ctx : Env → Env} {p} (l : Env) : p ≤ k → Path k ctx →
      Path k (fun e => route p l (ctx e))

theorem edit {k : Nat} {ctx : Env → Env} (path : Path k ctx) {e e' : Env} {v}
    (step : e' = write e k v) : ctx e' = write (ctx e) k v := by
  induction path with
  | root => exact step
  | left _ _ _ ih | right _ _ _ ih =>
    simp only [ih]
    funext q
    by_cases hq : q = k
    · subst q; simp [write, route]; omega
    · simp [route, write, hq]

/-- Height accounts for links above the edited leaf. Every inner page
has at least two children even after erasure, which leaves ranges intact. -/
inductive Layout : Nat → Nat → Prop where
  | leaf : Layout 0 1
  | pair {h n m} : Layout h n → Layout h m → Layout (h+1) (n+m)
  | more {h n m} : Layout (h+1) n → Layout h m → Layout (h+1) (n+m)

theorem depth {h n} (ok : Layout h n) : 2 ^ h ≤ n := by
  induction ok with
  | leaf => decide
  | pair _ _ a b => rw [Nat.pow_succ]; omega
  | more _ _ a _ => omega

end Yulang.UnifiedInference.LexicalPorts
