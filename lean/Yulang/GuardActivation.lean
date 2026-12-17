import Yulang.ResumerRegisters

/-!
The same delimiter can test multiple payloads, be skipped, and later
test more guards after resumption. Each activation has *one* private
parameter store. The observation below can inspect all cells and either
accept or continue. The visits can come from different shots and may
include the eventual value arm. They are not assumed to see equal data.

This is a register theorem. The cursor supplies visits. The unchanged
condition, when no private copy was made, concerns exactly the parameters,
not the rest of the register file.
-/
namespace Yulang.GuardActivation
open Fresh Fresh.ScriptHandler ResumerRegisters

variable {α β : Type}

structure Trial (α β : Type) where
  cells : Cells α
  inspect : Cells α → Option β

/-- The meaning of a guard's parameter accesses is lexically fixed. -/
def decideWith (a : Layer α) (ts : List (Trial α β)) : Option β :=
  ts.findSome? fun t => t.inspect (ScriptFair.restore a.span.owns a.store t.cells)

/-- A captured arm keeps the same immutable handle when `Pass` reinstates
    the delimiter. Only an accepted clause need leave the retry loop. -/
def retry (saved : Option (Snapshot α)) : List (Trial α β) → Option β
  | [] => none
  | t :: ts =>
    match t.inspect (resume saved.toList t.cells) with
    | some x => some x
    | none => retry saved ts

def Ready (a : Layer α) (saved : Option (Snapshot α)) (t : Trial α β) : Prop :=
  resume saved.toList t.cells = ScriptFair.restore a.span.owns a.store t.cells

theorem retry_exact (a : Layer α) (saved : Option (Snapshot α)) (ts : List (Trial α β))
    (h : ∀ t ∈ ts, Ready a saved t) :
    retry saved ts = decideWith a ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [retry, show resume saved.toList t.cells = _ from h t (by simp),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    unfold decideWith
    rfl

theorem shared (a : Layer α) (ts : List (Trial α β)) :
    retry (some (Snapshot.take a.span a.store)) ts = decideWith a ts := by
  apply retry_exact
  intro t _
  simp [Ready, resume_cons, Snapshot.restore_take, show ∀ c : Cells α, resume [] c = c from fun _ => rfl]

theorem omit_iff (a : Layer α) (t : Trial α β) :
    Ready a none t ↔ ∀ i, a.span.owns i = true → t.cells i = a.store i := by
  change t.cells = _ ↔ _
  rw [funext_iff]
  constructor
  · intro h i inside
    simpa [ScriptFair.restore, inside] using h i
  · intro h i
    cases inside : a.span.owns i
    · simp [ScriptFair.restore, inside]
    · simpa [ScriptFair.restore, inside] using h i inside

/-- A single valid save plan works for all later retries. In particular
    the current request does not have to touch the same ranges as the one
    that first activated this handler. -/
theorem saved_exact (a : Layer α) (ls : List (Layer α)) (ts : List (Trial α β))
    (h : touches a.span (freeze ls) = false →
      ∀ t ∈ ts, ∀ i, a.span.owns i = true → t.cells i = a.store i) :
    retry (protect false a.span (freeze ls) a.store) ts = decideWith a ts := by
  cases hit : touches a.span (freeze ls)
  · simp only [protect, hit, Bool.or_self, Bool.false_eq_true, ite_false]
    exact retry_exact a none ts (fun t ok => (omit_iff a t).mpr (h hit t ok))
  · simpa [protect, hit] using shared a ts

/-- Sufficient finite test: account for the writes of each visit.
    It is automatic, regardless of the writes, on an overlapping activation. -/
theorem writes_exact (a : Layer α) (ls : List (Layer α)) (ts : List (Trial α β))
    (h : ∀ t ∈ ts, ∃ ws, t.cells = writes (lookup ls a.store) ws ∧
        checked false a.span ls ws = true) :
    retry (protect false a.span (freeze ls) a.store) ts = decideWith a ts := by
  apply retry_exact
  intro t mem
  obtain ⟨ws, eq, ok⟩ := h t mem
  have restore := private_restore false a.span [] ls ws a.store ok
  have e : privateAt a.span [] = a.span.owns := by funext i; simp [privateAt]
  simpa [Ready, eq, saved, freeze, frame, e] using restore

/-- Losing the handle can *always* be distinguished by a Boolean guard
    if even one parameter differs. This does not depend on multiplicity. -/
theorem omitted_observable (a : Layer α) (cells : Cells α) (i : Nat)
    (atArg : a.span.owns i = true) (different : cells i ≠ a.store i) :
    ∃ t : Trial α Bool, t.cells = cells ∧ retry none [t] ≠ decideWith a [t] := by
  classical
  refine ⟨⟨cells, fun r => some (decide (r i = a.store i))⟩, rfl, ?_⟩
  simp [retry, ResumerRegisters.resume, decideWith, different, ScriptFair.restore, atArg]

end Yulang.GuardActivation
