import Lean

/-!
A certificate for suppressing the ordinary result of one strict
lexical exit. The observation window ends when the chosen label is
reached. A host failure, timeout, invalid image or abort may end the
invocation earlier. This is outer script control, not the scalar
machine inside an Eval or a proof of the Rust source-scope resolver.
-/
namespace Yulang.UnifiedInference.SubHandler.StrictExitPrefix

inductive Op where
  | advance
  | select (width : Nat)
  | jump (target : Nat)
  | pending
  | opaque
  deriving DecidableEq

def next (tape : List Op) (pc : Nat) : Option Nat :=
  match tape[pc]? with
  | some .advance => some (pc + 1)
  | some (.select width) => some (pc + width)
  | some (.jump target) => some target
  | _ => none

structure Witness where
  entry : Nat
  leave : Nat
  target : Nat
  owner : Nat
  labels : List (List Nat)
  original : List Op
  prepared : List Op

/-- Other labels may share the same operation key, not the jump slot. -/
def owns (w : Witness) : Bool :=
  ((w.labels[w.owner]?).bind List.head? == some w.leave) &&
  (List.range w.labels.length).all (fun l =>
    l == w.owner || !((w.labels[l]?).any (·.contains w.leave)))


def bounded (w : Witness) (pc : Nat) : Bool :=
  match w.prepared[pc]? with
  | some .advance => decide (pc + 1 ≤ w.leave)
  | some (.select size) => decide (0 < size ∧ pc + size ≤ w.leave)
  | _ => false

def before (w : Witness) := (List.range (w.leave - w.entry)).map (w.entry + ·)

def check (w : Witness) : Bool :=
  decide (w.entry ≤ w.leave ∧ w.leave < w.target ∧ w.target ≤ w.prepared.length ∧
    w.original[w.leave]? = some .pending ∧
    w.prepared[w.leave]? = some (.jump w.target) ∧ owns w = true ∧ w.target = w.original.length) &&
  (before w).all (fun pc => decide (w.original[pc]? = some .advance) && bounded w pc)

theorem check_exact {w : Witness} (ok : check w = true) :
    (w.entry ≤ w.leave ∧ w.leave < w.target ∧ w.target ≤ w.prepared.length ∧
      w.original[w.leave]? = some .pending ∧ w.prepared[w.leave]? = some (.jump w.target) ∧ owns w = true ∧ w.target = w.original.length) ∧
    ∀ pc, w.entry ≤ pc → pc < w.leave →
      w.original[pc]? = some .advance ∧ bounded w pc = true := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1, ?_⟩
  intro pc lower beforeLeave
  have mem : pc ∈ before w := by
    unfold before
    exact List.mem_map.mpr ⟨pc - w.entry, List.mem_range.mpr (by omega), by omega⟩
  exact ok.2 pc mem

theorem bounded_next {w : Witness} {pc : Nat} (ok : bounded w pc = true) :
    ∃ dest, next w.prepared pc = some dest ∧ pc < dest ∧ dest ≤ w.leave := by
  unfold bounded at ok
  split at ok <;> rename_i hint
  · simp only [decide_eq_true_eq] at ok
    exact ⟨pc+1, by simp [next, hint], by omega, ok⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨_, by simp [next, hint], by omega, ok.2⟩
  · contradiction

/-- A continuing outer dispatch records this next PC. Terminal failure
makes no further move. At the scope endpoint the activation ends. -/
inductive Seen (w : Witness) : Nat → Nat → Prop where
  | entry : Seen w 0 w.entry
  | step {count pc dest : Nat} : Seen w count pc → pc ≠ w.target →
      next w.prepared pc = some dest → Seen w (count + 1) dest

/-- Every continuing dispatch strictly advances the lower bound on the
PC, even if batching has changed the actual number of dispatches.
Within one activation only the owned jump can cross the prefix. -/
theorem ranked {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Seen w count pc) :
    (w.entry + count ≤ pc ∧ pc ≤ w.leave) ∨
      (pc = w.target ∧ w.entry + count ≤ w.leave + 1) := by
  have ⟨facts, beforeRule⟩ := check_exact checked
  induction execution with
  | entry => exact Or.inl ⟨by omega, facts.1⟩
  | @step count pc dest _ notDone move ih =>
    obtain ⟨lower, leave⟩ := ih.resolve_right (fun done => notDone done.1)
    rcases Nat.lt_or_eq_of_le leave with beforeLeave | atLeave
    · obtain ⟨j, trueMove, growing, bounded⟩ :=
        bounded_next (beforeRule pc (by omega) beforeLeave).2
      cases Option.some.inj (trueMove.symm.trans move)
      exact Or.inl ⟨by omega, bounded⟩
    · have last : next w.prepared pc = some w.target := by
        simp [next, atLeave, facts.2.2.2.2.1]
      exact Or.inr ⟨Option.some.inj (move.symm.trans last), by omega⟩

theorem no_fallthrough {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Seen w count pc) : (w.entry ≤ pc ∧ pc ≤ w.leave) ∨ pc = w.target := by
  rcases ranked checked execution with ⟨a,b⟩ | ⟨c,_⟩
  · exact Or.inl ⟨by omega,b⟩
  · exact Or.inr c

theorem dispatch_bound {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Seen w count pc) : count ≤ w.leave - w.entry + 1 := by
  rcases ranked checked execution with ⟨a,b⟩ | ⟨_,h⟩ <;> omega

/-- The witness controls every admitted intermediate PC, not just entry.
This ensures a batch can change the number of visited PCs, but cannot
skip past the recorded return jump into the remaining product. -/
theorem continuing {w : Witness} (checked : check w = true) (pc : Nat)
    (start : w.entry ≤ pc) (notPast : pc ≤ w.leave) :
    (∃ j, next w.prepared pc = some j ∧ pc < j ∧ j ≤ w.leave) ∨
      (pc = w.leave ∧ next w.prepared pc = some w.target) := by
  rcases Nat.lt_or_eq_of_le notPast with beforeLeave | atLeave
  · exact Or.inl (bounded_next ((check_exact checked).2 pc start beforeLeave).2)
  · exact Or.inr ⟨atLeave, by simp [next, atLeave, (check_exact checked).1.2.2.2.2.1]⟩

end Yulang.UnifiedInference.SubHandler.StrictExitPrefix
