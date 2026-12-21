import Yulang.ArrowPackets

/-!
Ordinary strict source calls and primitive operations evaluate two
operands in the same lexical environment. A return frame retains the
first operand while evaluating the second.
-/
namespace Yulang.SourceCalls
open UnifiedInference.ArrowPackets

variable {Name A : Type} [DecidableEq Name]

def slot (x : Name) : List (Option Name) → Option Nat
  | [] => none
  | y :: ys => if y = some x then some 0 else (slot x ys).map Nat.succ

def lookup (x : Name) : List (Option Name × A) → Option A
  | [] => none
  | (y,v) :: xs => if y = some x then some v else lookup x xs

theorem resolve_eq (x : Name) (env : List (Option Name × A)) :
    (slot x (env.map Prod.fst)).bind (fun i => (env.map Prod.snd)[i]?) = lookup x env := by
  induction env with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨y,v⟩ := b
    by_cases h : y = some x
    · simp [slot, lookup, h]
    · simp [slot, lookup, h, ← ih]
      cases slot x (xs.map Prod.fst) <;> simp

theorem temporary (x : Name) (env : List (Option Name)) :
    slot x (none :: env) = (slot x env).map Nat.succ := by simp [slot]

theorem arm (p k x : Name) (env : List (Option Name)) :
    slot x (some p :: some k :: env) =
      if p = x then some 0 else if k = x then some 1 else (slot x env).map (· + 2) := by
  by_cases a : p = x <;> by_cases b : k = x <;> simp [slot, a, b, Function.comp_def]

variable {n : Nat} {Key Atom : Type}

-- Use the kernel pair protocol for the evaluation order. Defunctionalize
-- the consumer in the return frame instead of allocating a pair.
variable (M : Machine n Key Atom)

theorem function_first (fn arg : Term n Key Atom) (env : List (Job n Key Atom)) :
    enter env (.pair fn arg) =
      .chain (.eval fn env) (.left (.eval arg env)) := rfl

theorem argument_next (arg : Job n Key Atom) (fn : Object n Key Atom) :
    accept M (.left arg) fn = .chain arg (.right fn) := rfl

def consume (op : Object n Key Atom → Object n Key Atom → Job n Key Atom) :
    Job n Key Atom → Job n Key Atom
  | .value (.pair x y) => op x y
  | _ => .stuck

theorem finish_eq (op : Object n Key Atom → Object n Key Atom → Job n Key Atom)
    (x y : Object n Key Atom) :
    consume op (accept M (.right x) y) = op x y := rfl

theorem strict_call (fn arg : Object n Key Atom) :
    consume (fun x y => call M x (.value y)) (accept M (.right fn) arg) =
      accept M (.apply (.value arg)) fn := rfl

-- Candidate handlers arrive in decreasing stack position. A callback
-- shield at 'upper' hides handlers below it only upon encountering the
-- matching activation. All candidates already visited are above that
-- activation. One saved head therefore suffices to filter this interval.
def discharge (upper : Nat) (best : Option Nat) : Option Nat :=
  best.filter (fun i => upper ≤ i)

theorem discharge_eq (upper : Nat) (seen : List Nat)
    (h : seen.Pairwise (· > ·)) :
    discharge upper seen.head? = (seen.filter (fun i => upper ≤ i)).head? := by
  cases seen with
  | nil => rfl
  | cons i is =>
    by_cases hi : upper ≤ i
    · simp [discharge, hi]
    · have tail : is.filter (fun j => decide (upper ≤ j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have lt : i > j := (List.pairwise_cons.mp h).1 j hj
        simp
        omega
      simp [discharge, hi, tail] <;> omega

-- A shield carried by an escaped value has no effect in the absence
-- of its corresponding activation.
theorem absent_eq (seen : List Nat) : discharge 0 seen.head? = seen.head? := by
  cases seen <;> simp [discharge]

/-!
For a re-entrant callback, the argument crosses each boundary in the
opposite direction. The result crosses in the original direction.
See also SignedCallback.call for the resolved higher-order semantics.
Only the visibility computation for a given list of events is modeled here.
-/
namespace Signed

def shift (state : Nat → Int) (i : Nat) (delta : Int) : Nat → Int :=
  fun j => if i = j then state j + delta else state j

theorem argument_result (state : Nat → Int) (i : Nat) (d : Int) :
    shift (shift state i (-d)) i d = state := by
  funext j
  by_cases h : i = j <;> simp [shift, h] <;> omega

theorem distinct (state : Nat → Int) {i j : Nat} (h : i ≠ j) (d : Int) :
    shift (shift state i (-d)) j d i = state i - d := by
  simp [shift, Ne.symm h]
  omega

-- Candidate numbers increase from the innermost handler outwards.
-- A live activation confirms the half-open intervals during which its
-- balance was nonzero. Absent activations contribute no intervals.
abbrev Span := Nat × Nat

def mark (s : Span) (ends : Nat → Nat) (i : Nat) : Nat :=
  if s.1 = i then max s.2 (ends i) else ends i

def marks (ss : List Span) : Nat → Nat :=
  ss.foldr mark (fun _ => 0)

def horizon (ends : Nat → Nat) : Nat → Nat
  | 0 => ends 0
  | j + 1 => max (horizon ends j) (ends (j + 1))

private theorem lt_max (k a b : Nat) : k < max a b ↔ k < a ∨ k < b := by omega

theorem marked (ss : List Span) (j k : Nat) :
    k < marks ss j ↔ ∃ s ∈ ss, s.1 = j ∧ k < s.2 := by
  induction ss with
  | nil => simp [marks]
  | cons s ss ih =>
    change k < mark s (marks ss) j ↔ _
    by_cases h : s.1 = j <;> simp [mark, h, lt_max, ih]

theorem blocked (ss : List Span) (j k : Nat) :
    k < horizon (marks ss) j ↔ ∃ s ∈ ss, s.1 ≤ j ∧ k < s.2 := by
  induction j with
  | zero => simp [horizon, marked]
  | succ j ih =>
    rw [horizon, lt_max, ih, marked]
    constructor
    · rintro (⟨s, hs, h, hk⟩ | ⟨s, hs, h, hk⟩) <;>
        exact ⟨s, hs, by omega, hk⟩
    · rintro ⟨s, hs, h, hk⟩
      by_cases hl : s.1 ≤ j
      · exact .inl ⟨s, hs, hl, hk⟩
      · exact .inr ⟨s, hs, by omega, hk⟩

theorem first_visible (ss : List Span) (candidates : List Nat) :
    candidates.find? (fun i => decide (horizon (marks ss) i ≤ i)) =
    candidates.find? (fun i => !(ss.any fun s => decide (s.1 ≤ i ∧ i < s.2))) := by
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [← Nat.not_lt, blocked]

-- Between two handlers only the end of a nonzero interval can improve
-- visibility. If no such interval ends, deleting the second candidate
-- preserves the first answer for every resolution of the live scopes.
theorem dominated (ss : List Span) (i j : Nat) (tail : List Nat)
    (order : i ≤ j)
    (noEnd : ∀ s ∈ ss, i < s.2 → j < s.2) :
    let accept := fun k => decide (horizon (marks ss) k ≤ k)
    (i :: j :: tail).find? accept = (i :: tail).find? accept := by
  dsimp
  by_cases h : horizon (marks ss) i ≤ i
  · simp [h]
  · obtain ⟨s, hs, lo, hi⟩ := (blocked ss i i).mp (Nat.lt_of_not_ge h)
    have hn : ¬horizon (marks ss) j ≤ j := Nat.not_le.mpr
      ((blocked ss j j).mpr ⟨s, hs, Nat.le_trans lo order, noEnd s hs hi⟩)
    simp [h, hn]

end Signed

end Yulang.SourceCalls
