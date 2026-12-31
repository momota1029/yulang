import Yulang.StructuralFocus

/-!
# Rejecting a left-nested union against a left-nested intersection

The focused scan counts calls directly. For the reference comparison
we model its recursive calls under left-to-right short-circuit
evaluation. We unfold the reference checker one step on each shape,
then identify the subproblems that the model visits. The model counts
neither equality tests nor machine instructions.
-/

namespace Yulang.StructuralDecisions.Focus.Skew

open SignedStructural
local notation "T" => Ty 0 Nat

def source : Nat → T
  | 0 => .base .int
  | n + 1 => .union (source n) (.base .bool)

def target : Nat → T
  | 0 => .base .str
  | m + 1 => .inter (target m) (.base .bool)

theorem size (n m : Nat) :
    nodes (source n) = 2 * n + 1 ∧ nodes (target m) = 2 * m + 1 := by
  constructor
  · induction n <;> simp only [source, nodes] <;> omega
  · induction m <;> simp only [target, nodes] <;> omega

private theorem scan_left {α : Type} (o : Ops α) (n m : Nat) :
    scan o (source (n + 1)) (target m) =
      o.observe (o.both (scan o (source n) (target m))
        (fun _ => scan o (.base .bool) (target m))) := by
  cases m <;> rw [scan.eq_def] <;> rfl

private theorem scan_right {α : Type} (o : Ops α) (m : Nat) :
    scan o (source 0) (target (m + 1)) =
      o.observe (o.both (scan o (source 0) (target m))
        (fun _ => scan o (source 0) (.base .bool))) := by
  rw [scan.eq_def]
  rfl

theorem scan_counted (n m : Nat) :
    scan counted (source n) (target m) = ⟨false, n + m + 1, 0⟩ := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => rw [scan.eq_def]; rfl
    | succ m ih => rw [scan_right, ih]; rfl
  | succ n ih => rw [scan_left, ih, Nat.succ_add]; rfl

theorem scan_plain (n m : Nat) : scan plain (source n) (target m) = false := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => rw [scan.eq_def]; rfl
    | succ m ih => rw [scan_right, ih]; rfl
  | succ n ih => rw [scan_left, ih]; rfl

def branches : Nat → Nat → Nat
  | 0, m => 1 + m
  | n + 1, 0 => 1 + (n + 1)
  | n + 1, m + 1 => 1 + branches n (m + 1) + branches (n + 1) m

theorem branches_zero (n : Nat) : branches n 0 = 1 + n := by
  cases n <;> rw [branches]

theorem branches_min (n m : Nat) : 2 ^ min n m ≤ branches n m := by
  induction n generalizing m with
  | zero => simp [branches]
  | succ n ih =>
    induction m with
    | zero => simp [branches]
    | succ m inner =>
      have left : 2 ^ min n m ≤ branches n (m + 1) :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (ih (m + 1))
      have right : 2 ^ min n m ≤ branches (n + 1) m :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) inner
      rw [show min (n + 1) (m + 1) = min n m + 1 by omega, Nat.pow_succ, branches]
      omega

theorem branches_lower (n : Nat) : 2 ^ n ≤ branches n n := by
  simpa using branches_min n n

/-- The recursive rule tests that remain after a single unfolding of
the reference checker on the four possible outer shapes. -/
inductive Rule where
  | reject
  | call (a b : T)
  | both (l r : Rule)
  | either (l r : Rule)

def Rule.answer : Rule → Bool
  | .reject => false
  | .call a b => check signedRowCheck a b
  | .both l r => l.answer && r.answer
  | .either l r => l.answer || r.answer

def Rule.calls : Rule → List (T × T)
  | .reject => []
  | .call a b => [(a, b)]
  | .both l r => if l.answer then l.calls ++ r.calls else l.calls
  | .either l r => if l.answer then l.calls else l.calls ++ r.calls

def frame (n m : Nat) : Rule :=
  let left := match n with
    | 0 => Rule.reject
    | i + 1 => Rule.both (.call (source i) (target m)) (.call (.base .bool) (target m))
  let right := match m with
    | 0 => Rule.reject
    | j + 1 => Rule.both (.call (source n) (target j)) (.call (source n) (.base .bool))
  .either left right

theorem check_step (n m : Nat) :
    check signedRowCheck (source n) (target m) = (frame n m).answer := by
  cases n <;> cases m <;>
    rw [check.eq_def] <;>
    simp [frame, Rule.answer, source, target, isRecord]

theorem check_rejects (n m : Nat) : check signedRowCheck (source n) (target m) = false := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => rw [check_step]; rfl
    | succ m ih =>
      rw [check_step]
      simp [frame, Rule.answer, ih]
  | succ n ih =>
    induction m with
    | zero =>
      rw [check_step]
      simp [frame, Rule.answer, ih]
    | succ m inner =>
      rw [check_step]
      simp [frame, Rule.answer, ih, inner]

def children (n m : Nat) : List (Nat × Nat) :=
  (match n with | 0 => [] | i + 1 => [(i, m)]) ++
  (match m with | 0 => [] | j + 1 => [(n, j)])

/-- Both rule tests fail at their first recursive call. This identifies
the list of immediate calls in the short-circuit model, with their
actual endpoints, and the recurrence for the full tree of such calls. -/
theorem reference_calls (n m : Nat) :
    (frame n m).calls = (children n m).map (fun z => (source z.1, target z.2)) ∧
    branches n m = 1 + ((children n m).map (fun z => branches z.1 z.2)).sum := by
  constructor
  · cases n <;> cases m <;> simp [frame, Rule.calls, Rule.answer,
      check_rejects, children]
  · cases n <;> cases m <;> rw [branches] <;>
      simp [branches_zero, children] <;> first | omega | (rw [branches]; omega)

/-- The depth of each endpoint is recovered from its node count.
Here the reference model's cost is expressed directly in terms of
the first-level calls selected by the actual Boolean comparisons. -/
theorem branches_step (n m : Nat) :
    branches n m = 1 + ((frame n m).calls.map
      (fun z => branches (nodes z.1 / 2) (nodes z.2 / 2))).sum := by
  obtain ⟨trace, count⟩ := reference_calls n m
  rw [count, trace, List.map_map]
  have recover (z : Nat × Nat) :
      branches (nodes (source z.1) / 2) (nodes (target z.2) / 2) = branches z.1 z.2 := by
    obtain ⟨s, t⟩ := size z.1 z.2
    congr 1 <;> omega
  simp only [Function.comp_def, recover]

end Yulang.StructuralDecisions.Focus.Skew
