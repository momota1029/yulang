import Yulang.ReadProjection

/-!
# Reusing reads from defaults

The scope walk supplies the two lists of active bindings separately at
each use. A default may see preceding fields and bind further names.
For callers at or outside the default's root, only membership in this
inner list matters. This makes no assumption about the outer list.
-/
namespace Yulang.UnifiedInference.ReadProjection

variable {N S A : Type}

theorem threshold_append [DecidableEq N] (word : N) (outer inner : List (N × Nat)) :
    threshold word (outer ++ inner) = max (threshold word outer) (threshold word inner) := by
  induction outer with
  | nil => simp [threshold]
  | cons b bs ih =>
    obtain ⟨x,d⟩ := b
    by_cases he : x = word <;> simp [threshold, he, ih, Nat.max_assoc]

def binds [DecidableEq N] (bs : List (N × Nat)) (word : N) : Bool :=
  bs.any fun b => decide (b.1 = word)

/-- A match anywhere in the inner list hides the read even at the
default's own depth. A miss preserves the exact outer threshold. -/
theorem threshold_deep [DecidableEq N] (word : N) (outer inner : List (N × Nat))
    {k : Nat} (deep : ∀ b ∈ inner, k ≤ b.2) :
    if binds inner word then k < threshold word (outer ++ inner)
    else threshold word (outer ++ inner) = threshold word outer := by
  rw [threshold_append]
  induction inner with
  | nil => simp [binds, threshold]
  | cons b bs ih =>
    obtain ⟨x,d⟩ := b
    specialize ih (fun b hb => deep b (List.mem_cons_of_mem _ hb))
    have hd : k ≤ d := deep (x,d) (by simp)
    by_cases he : x = word
    · simp [binds, threshold, he]
      omega
    · have skip : binds ((x,d) :: bs) word = binds bs word := by
        change (decide (x = word) || binds bs word) = _
        rw [decide_eq_false he, Bool.false_or]
      simpa [skip, threshold, he] using ih

structure DefaultUse (Name Site Aux : Type) where
  event : Event Name Site Aux
  outer : List (Name × Nat)
  inner : List (Name × Nat)

def full (x : DefaultUse N S A) : Raw N S A := ⟨x.event, x.outer ++ x.inner⟩

/-- Drop hidden occurrences once, retaining the outer binding information
of surviving reads. Qualified paths and auxiliary events always survive. -/
def retain [DecidableEq N] (x : DefaultUse N S A) : Option (Raw N S A) :=
  if admit (binds x.inner) x.event then some ⟨x.event, x.outer⟩ else none

theorem defaults_cut [DecidableEq N] (xs : List (DefaultUse N S A))
    {j k : Nat} (outside : j ≤ k) (deep : ∀ x ∈ xs, ∀ b ∈ x.inner, k ≤ b.2) :
    cut j (summary (xs.filterMap retain)) = cut j (summary (xs.map full)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun y hy => deep y (List.mem_cons_of_mem _ hy))
    rw [show x :: xs = [x] ++ xs from rfl, List.filterMap_append, List.map_append,
      summary_append, summary_append, cut, cut, List.filter_append, List.filter_append]
    refine congr (congrArg List.append ?_) ih
    obtain ⟨e,outer,inner⟩ := x
    cases e with
    | side => rfl
    | ref word site mode =>
      have h := threshold_deep word outer inner (k := k) (deep ⟨.ref word site mode,outer,inner⟩ (by simp))
      cases hb : binds inner word
      · simp [hb] at h
        cases mode <;> simp [summary, retain, admit, full, entry, hb, h]
      · simp [hb] at h
        have hidden : ¬ threshold word (outer ++ inner) ≤ j := by omega
        cases mode <;> simp [summary, retain, admit, full, entry, hb, hidden]

theorem defaults_exact [DecidableEq N] (xs : List (DefaultUse N S A))
    {j k : Nat} (outside : j ≤ k) (deep : ∀ x ∈ xs, ∀ b ∈ x.inner, k ≤ b.2)
    (bound : N → Bool) :
    project j bound (summary (xs.filterMap retain)) = (xs.map full).filterMap (direct j bound) := by
  rw [← project_exact, project, project, defaults_cut xs outside deep]

def isRef : Event N S A → Bool
  | .ref .. => true
  | .side _ => false

/-- Separating the auxiliary stream before summarizing retains reference
order, modes, sites and multiplicity. -/
theorem split_events [DecidableEq N] (k : Nat) (bound : N → Bool) (xs : List (Raw N S A)) :
    project k bound (summary (xs.filter fun x => isRef x.event)) =
      (project k bound (summary xs)).filter isRef := by
  rw [project_exact, project_exact, List.filterMap_filter, List.filter_filterMap]
  apply congrArg (fun f => xs.filterMap f)
  funext x
  obtain ⟨e,bs⟩ := x
  cases e with
  | side => rfl
  | ref n site mode =>
    cases mode <;> cases hb : bound n <;> cases hs : shadowed n k bs <;>
      simp [direct, isRef, hb, hs, Option.filter]

private theorem restore [DecidableEq N] (name : N) (es : List (Event N S A)) (rest : Reads S A) :
    { (es.filter isRef).foldr (record name) rest with
      side := (es.foldr (record name) rest).side } = es.foldr (record name) rest := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | side a => exact congrArg (record name (.side a)) ih
    | ref n site mode =>
      have step := congrArg (record name (.ref n site mode)) ih
      cases mode <;> exact step

/-- Replay the reference summary and the ordered auxiliary stream
independently. Their combined result agrees with the joint walk. -/
theorem split_reads [DecidableEq N] (k : Nat) (bound : N → Bool) (name : N)
    (xs : List (Raw N S A)) (rest : Reads S A) :
    { (project k bound (summary (xs.filter fun x => isRef x.event))).foldr (record name) rest with
      side := (xs.filterMap fun x => match x.event with
        | .side a => some a
        | .ref .. => none) ++ rest.side } = scan k bound name xs rest := by
  rw [split_events]
  have h := restore name (project k bound (summary xs)) rest
  rw [observations, side_events] at h
  exact h

end Yulang.UnifiedInference.ReadProjection
