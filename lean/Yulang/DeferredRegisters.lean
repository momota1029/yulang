import Yulang.ResumerRegisters

/-! A private range backed by live registers and a first-write log.
An enclosing capture can leave this range parked until a conflicting write.
At a conflict or server fork, materialize a dense snapshot.
Shots with pending choices also expose the original sequence of writes. -/
namespace Yulang.DeferredRegisters
open Fresh Fresh.ScriptHandler Yulang.ResumerRegisters

variable {α : Type}

inductive Event (α : Type) where
  | write (i : Nat) (value : α)
  | materialize
  | shot (pending : Bool)

abbrev Log (α : Type) := List (Nat × α)

inductive Backing (α : Type) where
  | sparse (undo : Log α)
  | dense (snap : Snapshot α)

structure State (α : Type) where
  live : Cells α
  saved : Backing α

def Valid (w : Span) (original : Cells α) (s : State α) : Prop :=
  match s.saved with
  | .dense snap => snap = Snapshot.take w original
  | .sparse undo =>
    (undo.map Prod.fst).Nodup ∧
    (∀ p ∈ undo, w.owns p.1 = true ∧ p.2 = original p.1) ∧
    (∀ i, w.owns i = true → i ∉ undo.map Prod.fst → s.live i = original i)

/-- A parked loan keeps the same log through any writes outside its range,
including replay of an enclosing loan's log with disjoint keys. -/
theorem parked_valid {w : Span} {original live : Cells α} {undo : Log α}
    (ok : Valid w original ⟨live, .sparse undo⟩) (ws : Log α)
    (outside : ∀ p ∈ ws, w.owns p.1 = false) :
    Valid w original ⟨writes live ws, .sparse undo⟩ := by
  obtain ⟨unique, values, clean⟩ := ok
  exact ⟨unique, values, fun i inside miss =>
    (unchanged w.owns live ws outside i inside).trans (clean i inside miss)⟩

-- This statement accepts any enumeration of the distinct entries.
theorem replay {w : Span} {original live : Cells α} {undo : Log α}
    (ok : Valid w original ⟨live, .sparse undo⟩) :
    writes live undo = ScriptFair.restore w.owns original live := by
  obtain ⟨unique, values, clean⟩ := ok
  funext i
  by_cases mem : i ∈ undo.map Prod.fst
  · obtain ⟨⟨j, v⟩, hit, rfl⟩ := List.mem_map.mp mem
    have facts := values _ hit
    rw [ScriptTail.install _ _ unique j v hit]
    simpa [ScriptFair.restore, facts.1] using facts.2
  · rw [ScriptTail.outside _ _ _ mem]
    unfold ScriptFair.restore
    split
    · exact clean i (by assumption) mem
    · rfl

/-- Drop the middle capture of the same span. A key changed on both
sides of that capture must keep the older first write. -/
def rewind (older younger : Log α) : Log α :=
  older ++ younger.filter (fun p => decide (p.1 ∉ older.map Prod.fst))

theorem rewind_valid {w : Span} {original middle live : Cells α} {older younger : Log α}
    (first : Valid w original ⟨middle, .sparse older⟩)
    (second : Valid w middle ⟨live, .sparse younger⟩) :
    Valid w original ⟨live, .sparse (rewind older younger)⟩ := by
  obtain ⟨unique, values, clean⟩ := first
  obtain ⟨unique', values', clean'⟩ := second
  refine ⟨?_, ?_, ?_⟩
  · rw [rewind, List.map_append, List.nodup_append]
    refine ⟨unique, unique'.sublist (List.filter_sublist.map _), ?_⟩
    intro i old j new eq
    obtain ⟨p, kept, rfl⟩ := List.mem_map.mp new
    exact (of_decide_eq_true (List.mem_filter.mp kept).2) (eq ▸ old)
  · intro p mem
    rcases List.mem_append.mp mem with old | new
    · exact values p old
    obtain ⟨hit, miss⟩ := List.mem_filter.mp new
    obtain ⟨inside, atMiddle⟩ := values' p hit
    exact ⟨inside, atMiddle.trans (clean _ inside (of_decide_eq_true miss))⟩
  · intro i inside miss
    rw [rewind, List.map_append, List.mem_append, not_or] at miss
    have unchanged : i ∉ younger.map Prod.fst := by
      intro hit
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hit
      exact miss.2 (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨mem, decide_eq_true miss.1⟩, rfl⟩)
    exact (clean' i inside unchanged).trans (clean i inside miss.1)

theorem rewind_replay {w : Span} {original middle live : Cells α} {older younger : Log α}
    (first : Valid w original ⟨middle, .sparse older⟩)
    (second : Valid w middle ⟨live, .sparse younger⟩) :
    writes live (rewind older younger) = writes (writes live younger) older := by
  rw [replay (rewind_valid first second), replay second]
  have valid : Valid w original ⟨ScriptFair.restore w.owns middle live, .sparse older⟩ := by
    obtain ⟨unique, values, clean⟩ := first
    refine ⟨unique, values, ?_⟩
    intro i inside miss
    simpa [ScriptFair.restore, inside] using clean i inside miss
  rw [replay valid]
  funext i
  cases h : w.owns i <;> simp [ScriptFair.restore, h]

def materialize (w : Span) (s : State α) : Snapshot α :=
  match s.saved with
  | .dense snap => snap
  | .sparse undo => Snapshot.take w (writes s.live undo)

theorem materialize_exact {w : Span} {original : Cells α} {s : State α}
    (ok : Valid w original s) : materialize w s = Snapshot.take w original := by
  obtain ⟨live, saved⟩ := s
  cases saved with
  | dense => exact ok
  | sparse undo =>
    have same : (fun j : Fin w.size => writes live undo (w.first + j.val)) =
        (fun j : Fin w.size => original (w.first + j.val)) := by
      funext j
      rw [replay ok]
      simp [ScriptFair.restore, Span.owns]
    simp only [materialize, Snapshot.take, same]

def record (w : Span) (s : State α) (i : Nat) : Backing α :=
  match s.saved with
  | .dense snap => .dense snap
  | .sparse undo =>
    if w.owns i = true ∧ i ∉ undo.map Prod.fst then .sparse ((i, s.live i) :: undo)
    else .sparse undo

theorem write_valid {w : Span} {original : Cells α} {s : State α}
    (ok : Valid w original s) (i : Nat) (v : α) :
    Valid w original ⟨fun j => if j = i then v else s.live j, record w s i⟩ := by
  obtain ⟨live, saved⟩ := s
  cases saved with
  | dense => exact ok
  | sparse undo =>
    obtain ⟨unique, values, clean⟩ := ok
    simp only [record]
    split
    · next h =>
      refine ⟨List.nodup_cons.mpr ⟨h.2, unique⟩, ?_, ?_⟩
      · intro p mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨h.1, clean i h.1 h.2⟩
        · exact values _ tail
      · intro j inside miss
        simp only [List.map_cons, List.mem_cons, not_or] at miss
        exact (ite_eq_right miss.1).trans (clean j inside miss.2)
    · next h =>
      refine ⟨unique, values, ?_⟩
      intro j inside miss
      have ne : j ≠ i := by rintro rfl; exact h ⟨inside, miss⟩
      exact (ite_eq_right ne).trans (clean j inside miss)

def step (w : Span) (s : State α) : Event α → State α × Log α
  | .write i v => (⟨fun j => if j = i then v else s.live j, record w s i⟩, [])
  | .materialize => (⟨s.live, .dense (materialize w s)⟩, [])
  | .shot pending =>
    match pending, s.saved with
    | false, .sparse undo => (⟨writes s.live undo, .sparse []⟩, [])
    | _, _ =>
      let snap := materialize w s
      (⟨snap.restore s.live, .dense snap⟩, if pending then snap.puts s.live else [])

def run (w : Span) (s : State α) : List (Event α) → Cells α × Log α
  | [] => (s.live, [])
  | e :: es =>
    let (next, log) := step w s e
    let (last, more) := run w next es
    (last, log ++ more)

theorem step_exact {w : Span} {original : Cells α} {s : State α}
    (ok : Valid w original s) (e : Event α) :
    let t := step w s e
    let eager := step w ⟨s.live, .dense (Snapshot.take w original)⟩ e
    Valid w original t.1 ∧ eager = (⟨t.1.live, .dense (Snapshot.take w original)⟩, t.2) := by
  have same := materialize_exact ok
  obtain ⟨live, saved⟩ := s
  cases e with
  | write i v => exact ⟨write_valid ok i v, rfl⟩
  | materialize => exact ⟨same, rfl⟩
  | shot pending =>
    cases saved with
    | dense snap =>
      have eq : snap = Snapshot.take w original := ok
      subst snap
      cases pending <;> exact ⟨rfl, rfl⟩
    | sparse undo =>
      cases pending with
      | false =>
        simp only [step, replay ok, materialize, Snapshot.restore_take]
        simp [Valid, ScriptFair.restore]
        intro i hit bad
        simp [hit] at bad
      | true =>
        change Snapshot.take w (writes live undo) = Snapshot.take w original at same
        simp [step, materialize, same, Valid]

theorem run_exact {w : Span} {original : Cells α} (s : State α)
    (ok : Valid w original s) (events : List (Event α)) :
    run w s events = run w ⟨s.live, .dense (Snapshot.take w original)⟩ events := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨next, eager⟩ := step_exact ok e
    simp only [run, eager, ← ih _ next]

/-- A register transfer still logs the old destination on a self-copy.
    Otherwise the new contents are read from the unchanged register file.
    Integer buffer ownership is not observable in this model. -/
def transfer (w : Span) (s : State α) (src dst : Nat) : State α :=
  ⟨if src = dst then s.live else fun i => if i = dst then s.live src else s.live i,
    record w s dst⟩

/-- Logging before reading the source and reusing the destination has
    the same live values and write trace as first copying the source
    into a temporary, even across later shots with pending choices. -/
theorem transfer_exact {w : Span} {original : Cells α} (s : State α)
    (ok : Valid w original s) (src dst : Nat) (events : List (Event α)) :
    run w (transfer w s src dst) events =
      run w ⟨s.live, .dense (Snapshot.take w original)⟩ (.write dst (s.live src) :: events) := by
  rw [← run_exact s ok, run]
  have eq : transfer w s src dst = (step w s (.write dst (s.live src))).1 := by
    unfold transfer
    by_cases alias : src = dst
    · subst src
      simp only [step, ite_true]
      congr 1
      funext i
      split
      · subst i
        rfl
      · rfl
    · simp only [alias, ite_false, step]
  rw [eq]
  rfl

theorem multishot (w : Span) (original : Cells α) (events : List (Event α)) :
    run w ⟨original, .sparse []⟩ events =
      run w ⟨original, .dense (Snapshot.take w original)⟩ events :=
  run_exact _ (by simp [Valid]) events

end Yulang.DeferredRegisters
