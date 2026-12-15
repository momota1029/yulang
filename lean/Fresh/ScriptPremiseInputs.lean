import Fresh.IntervalWhereSize

/-! §6.3. The nominal script layout serializes the head parameters as a
    right-nested product in declaration order. A child receives a receiver
    parameter and either a primitive or another parameter as its key. -/
namespace Fresh.Effect.ScriptRows.Prerequisites.Inputs
open Fresh.Interval Fresh.Interval.Where
open Named (Term eval)
open Scc.Constrained (vars)

def tuple : List Nat → Term
  | [] => .any
  | x :: xs => .arr (.var x) (tuple xs)

def head (name : String) (arity role : Nat) (key : Base) : Pattern :=
  ⟨role, [.app name (tuple (List.range arity)), .atom key]⟩

inductive Key where
  | fixed (b : Base)
  | parameter (i : Nat)
  deriving DecidableEq

def Key.term : Key → Term
  | .fixed b => .atom b
  | .parameter i => .var i

def child (role i : Nat) (k : Key) : Pattern := ⟨role, [.var i, k.term]⟩

def Accept (n i : Nat) (k : Key) :=
  i < n ∧ match k with
    | .fixed _ => True
    | .parameter j => j < n ∧ j ≠ i

private theorem parameters (xs : List Nat) : vars (tuple xs) = xs := by
  induction xs <;> simp_all [vars,tuple]

-- Keep the counting argument constructive, including the range lemma.
private theorem occurrences (n i : Nat) :
    (List.range n).count i = if i < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.count_append,ih]
    simp [List.count_cons]
    split <;> split <;> split <;> omega

variable {n role outer i : Nat} {k : Key} {name : String} {key : Base}

theorem smaller_iff :
    smaller (child role i k) (head name n outer key) = true ↔ Accept n i k := by
  have upper (x : Nat) : (head name n outer key).variables.count x =
      if x < n then 1 else 0 := by
    simp only [Pattern.variables,head,List.flatMap_cons,List.flatMap_nil,vars,parameters,
      List.append_nil,occurrences]
  have mass : (child role i k).mass < (head name n outer key).mass := by
    have h : 0 < Where.nodes (tuple (List.range n)) := by
      cases tuple (List.range n) <;> simp [Where.nodes]
    cases k <;> simp [child,Key.term,head,Pattern.mass,Where.nodes] <;> omega
  rw [smaller_exact, Smaller, and_iff_right mass]
  simp only [upper]
  cases k with
  | fixed b =>
    simp [child,Key.term,Pattern.variables,vars,List.count_cons,Accept]
    constructor
    · intro h
      specialize h i
      simp at h
      split at h <;> omega
    · intro hi x
      by_cases h : i = x
      · subst x; simp [hi]
      simp [h]
  | parameter j =>
    simp [child,Key.term,Pattern.variables,vars,List.count_cons,Accept]
    constructor
    · intro h
      have a := h i
      have b := h j
      simp at a b
      split at a <;> split at a <;> split at b <;> split at b <;> refine ⟨?_,?_,?_⟩ <;> omega
    · rintro ⟨hi,hj,ne⟩ x
      by_cases a : j = x
      · subst x; simp [hj,Ne.symm ne]
      by_cases b : i = x
      · subst x; simp [hi,ne]
      simp [a,b]

theorem universal_iff :
    Accept n i k ↔ ∀ σ, ((child role i k).apply σ).mass <
      ((head name n outer key).apply σ).mass :=
  smaller_iff.symm.trans (universal _ _)

/-- Open method checking must agree on both inputs for every instantiation.
    A single closed key that happens to coincide does not suffice. -/
private theorem key_eq {a b : Key} (h : ∀ σ, eval σ a.term = eval σ b.term) : a = b := by
  cases a <;> cases b <;> simp [Key.term,eval] at h ⊢
  · exact h (fun _ => .any)
  · cases h (fun _ => .any)
  · cases h (fun _ => .any)
  · rename_i i j
    by_cases ne : i = j
    · exact ne
    have bad := h (fun x => if x = i then .any else .atom .int)
    simp [Ne.symm ne] at bad

theorem input_eq_iff {other j : Nat} {otherKey : Key} :
    (∀ σ, (child role i k).apply σ = (child other j otherKey).apply σ) ↔
      role = other ∧ i = j ∧ k = otherKey := by
  constructor
  · intro h
    simp only [child,Pattern.apply,Goal.mk.injEq,List.map_cons,List.map_nil,
      List.cons.injEq,Named.eval] at h
    exact ⟨(h (fun _ => .any)).1,
      Key.parameter.inj (key_eq (a := .parameter i) (b := .parameter j) fun σ => (h σ).2.1),
      key_eq fun σ => (h σ).2.2.1⟩
  · rintro ⟨rfl,rfl,rfl⟩ σ; rfl

end Fresh.Effect.ScriptRows.Prerequisites.Inputs
