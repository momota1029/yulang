import Yulang.ColumnApplications

/-!
§4.7b. A mapper can reuse a column below a product only when every
source has the same enclosing heads and the same column at that path.
A tuple head includes its arity. An open packet contributes no head.
Names and closed shapes are interned consistently within one query.
-/
namespace Yulang.ColumnPaths

open ColumnApplications

abbrev Path := List Nat
abbrev View := Path → Option Nat

def below (v : View) (k : Nat) : View := fun p => v (k :: p)

def trace (v : View) : Path → Option (List Nat)
  | [] => v [] |>.map (fun x => [x])
  | k :: p => do
    let x ← v []
    let xs ← trace (below v k) p
    return x :: xs

def meet (v w : View) : View := fun p =>
  if v p = w p then v p else none

def common : List View → View
  | [] => fun _ => none
  | [v] => v
  | v :: w :: vs => meet v (common (w :: vs))

variable {v w : View} {p : Path} {a : Nat} {xs : List Nat}

theorem meet_iff : meet v w p = some a ↔ v p = some a ∧ w p = some a := by
  unfold meet
  split <;> simp_all
  grind

theorem root (v : View) (x : List Nat) :
    trace v [] = some x ↔ ∃ a, v [] = some a ∧ x = [a] := by
  cases h : v [] <;> simp [trace, h, eq_comm]

theorem child (v : View) (k : Nat) (p : Path) (x : List Nat) :
    trace v (k :: p) = some x ↔
    ∃ a s, v [] = some a ∧ trace (below v k) p = some s ∧ x = a :: s := by
  cases h : v [] <;> cases ht : trace (below v k) p <;> simp [trace, h, ht, eq_comm]

theorem trace_meet :
    trace (meet v w) p = some xs ↔ trace v p = some xs ∧ trace w p = some xs := by
  induction p generalizing v w xs with
  | nil =>
    rw [root, root, root]
    simp only [meet_iff]
    grind
  | cons k p ih =>
    have h : below (meet v w) k = meet (below v k) (below w k) := rfl
    rw [child, child, child]
    simp only [h, meet_iff, ih]
    grind

theorem endpoint (h : trace v p = some xs) : ∃ a, v p = some a := by
  induction p generalizing v xs with
  | nil =>
    obtain ⟨a, ha, _⟩ := (root _ _).mp h
    exact ⟨a, ha⟩
  | cons k p ih =>
    obtain ⟨_, _, _, hp, _⟩ := (child _ _ _ _).mp h
    exact ih hp

theorem blocked (hne : v [] ≠ w []) : trace (meet v w) p = none := by
  cases p <;> simp [trace, meet, hne]

theorem common_iff (vs : List View) :
    trace (common vs) p = some xs ↔ vs ≠ [] ∧ ∀ v ∈ vs, trace v p = some xs := by
  induction vs with
  | nil =>
    refine ⟨fun h => ?_, by simp⟩
    obtain ⟨_, h⟩ := endpoint h
    simp [common] at h
  | cons v vs ih =>
    cases vs with
    | nil => simp [common]
    | cons w ws =>
      rw [common, trace_meet, ih]
      simp

theorem agree_trace (vs : List View) (p : Path) :
    trace (common vs) p = agree (vs.map fun v => trace v p) := by
  apply Option.ext
  intro x
  simp [common_iff, agree_iff]

theorem checked_sources {q : ColumnOrigins.Query} {ids : List Nat} {rigid : Bool}
    {picked : Option Nat} {fixed : Nat → View} {base : View}
    (ok : ColumnOrigins.check q ids rigid picked = true)
    (pin : Summary q (fun n => trace (fixed n) p) (trace base p))
    (env : Nat → View) :
    trace (common ((if rigid then [base] else []) ++ ids.map env)) p = some xs ↔
    Uniform q (fun n => trace (fixed n) p) (fun n => trace (env n) p) xs := by
  rw [agree_trace, ← checked_iff ok pin]
  cases rigid <;> simp [specialize, Function.comp_def]

/-- A finite record of the heads on one application. -/
abbrev Row := List (Path × Nat)

def read (r : Row) : View := fun p => r.lookup p

def keys (r : Row) : List Path := r.map Prod.fst

def check (inputs : List Row) (out : Row) : Bool :=
  (keys out ++ inputs.flatMap keys).all fun p =>
    trace (read out) p == trace (common (inputs.map read)) p

theorem located {r : Row} (h : trace (read r) p = some xs) : p ∈ keys r := by
  obtain ⟨a, ha⟩ := endpoint h
  unfold read at ha
  clear h
  induction r with
  | nil => simp at ha
  | cons kv r ih =>
    by_cases k : p = kv.1
    · simp [keys, k]
    · have t : r.lookup p = some a := by
        have diff : (p == kv.1) = false := by simpa using k
        simpa [List.lookup, diff] using ha
      exact List.mem_cons_of_mem _ (ih t)

theorem check_iff (inputs : List Row) (out : Row) :
    check inputs out = true ↔ ∀ p,
    trace (read out) p = trace (common (inputs.map read)) p := by
  simp only [check, List.all_eq_true, beq_iff_eq]
  refine ⟨fun ok p => ?_, fun h p _ => h p⟩
  by_cases k : p ∈ keys out ++ inputs.flatMap keys
  · exact ok p k
  cases ho : trace (read out) p with
  | some xs => exact (k (List.mem_append_left _ (located ho))).elim
  | none =>
    cases hi : trace (common (inputs.map read)) p with
    | none => rfl
    | some xs =>
      obtain ⟨h, all⟩ := (common_iff _).mp hi
      cases inputs with
      | nil => simp at h
      | cons v vs =>
        have key := located (all (read v) (by simp))
        exact (k (by simp [key])).elim

theorem verified {inputs : List Row} {out : Row} (ok : check inputs out) :
    trace (read out) p = some xs ↔
    inputs ≠ [] ∧ ∀ v ∈ inputs, trace (read v) p = some xs := by
  rw [(check_iff _ _).mp ok p, common_iff]
  simp

theorem same_parent (h : v [] = some a) (k : Nat) (t : Nat) (hk : v [k] = some t)
    (h' : w [] = some a) (hk' : w [k] = some t) :
    trace (meet v w) [k] = some [a,t] := by
  rw [trace_meet]
  simp [trace, below, h, hk, h', hk']

end Yulang.ColumnPaths
