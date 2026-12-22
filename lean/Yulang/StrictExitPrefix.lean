import Lean

/-!
A certificate for suppressing the ordinary result of one strict
lexical exit. The observation window ends when the chosen label is
reached. A host failure, timeout, invalid image or abort may end the
invocation earlier. This is outer script control, not the scalar
machine inside an Eval or a proof of the Rust source-scope resolver.
-/
namespace Yulang.UnifiedInference.SubHandler.StrictExitPrefix

inductive PackKind where
  | generic | ints | floats
  deriving DecidableEq

inductive ColumnKind where
  | lengths | append | concat
  deriving DecidableEq

inductive Op where
  | advance
  | listLength
  | listAlias (target source : Nat)
  | listPack (target : Nat) (sources : List Nat) (kind : PackKind)
  | rowColumn (kind : ColumnKind) (target : Nat) (sources : List Nat)
  | listSelect (test target yes no : Nat)
  | listSelectBatch (test first : Nat) (fields : List (Nat × Nat))
  | select (width : Nat)
  | jump (target : Nat)
  | unless (target : Nat)
  | pending
  | opaque
  deriving DecidableEq

def next (tape : List Op) (pc : Nat) : Option Nat :=
  match tape[pc]? with
  | some .advance | some .listLength | some (.listAlias _ _) | some (.listPack _ _ _) | some (.rowColumn _ _ _) => some (pc + 1)
  | some (.listSelect _ _ _ _) => some (pc + 1)
  | some (.listSelectBatch _ _ fields) => some (pc + fields.length)
  | some (.select width) => some (pc + width)
  | some (.jump target) => some target
  | some (.unless _) => some (pc + 1)
  | _ => none

/-- An unless can either fall through or take its forward edge.
Other opcodes have at most one continuing outer successor. -/
def successors (tape : List Op) (pc : Nat) : List Nat :=
  match tape[pc]? with
  | some (.unless target) => [pc + 1, target]
  | _ => (next tape pc).toList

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
  | some .advance | some (.listAlias _ _) | some (.listPack _ _ _) | some (.rowColumn _ _ _) => decide (pc + 1 ≤ w.leave)
  | some (.listSelect _ _ _ _) => decide (pc + 1 ≤ w.leave)
  | some (.listSelectBatch _ _ fields) => decide (4 ≤ fields.length ∧ pc + fields.length ≤ w.leave)
  | some (.select size) => decide (0 < size ∧ pc + size ≤ w.leave)
  | some (.jump target) | some (.unless target) => decide (pc < target ∧ target ≤ w.leave)
  | _ => false

/-- A pack never changes successor. The operands survive representation
selection; the image validator, not this control certificate, checks masks. -/
def packPreserved (target : Nat) (sources : List Nat) (prepared : Option Op) : Bool :=
  match prepared with
  | some (.listPack dst inputs kind) =>
    target == dst && sources == inputs &&
      (kind == .generic || decide (1 < sources.length))
  | _ => false

/-- The size column takes existing row registers. Joining a payload requires
the immediately preceding size column for those same rows in the same order.
The checker sees the actual registers in both tapes, not their element values. -/
def columnPreserved (original prepared : List Op) (pc : Nat) (kind : ColumnKind)
    (target : Nat) (sources : List Nat) : Bool :=
  prepared[pc]? == some (.rowColumn kind target sources) &&
    match kind with
    | .lengths => !sources.isEmpty && sources.all (fun src => decide (src < target))
    | .append | .concat =>
      (if kind == .append then decide (sources.length = 2) else decide (3 ≤ sources.length)) &&
        match pc with
        | 0 => false
        | prev + 1 =>
          match original[prev]? with
          | some (.rowColumn .lengths sizes rows) =>
            prepared[prev]? == some (.rowColumn .lengths sizes rows) &&
            rows == sources && decide (sizes < target) && rows.all (fun src => decide (src < sizes))
          | _ => false

def listSelectInputs (test target yes no : Nat) : Bool :=
  decide (test < target ∧ yes < target ∧ no < target)

/-- Field pairs follow VM dispatch order: false arm first, true arm second.
The batch replaces only its first instruction; other entry points can
still execute the unchanged single lanes. -/
def listSelectPreserved (original prepared : List Op) (pc test target yes no : Nat) : Bool :=
  listSelectInputs test target yes no &&
    match prepared[pc]? with
    | some (.listSelectBatch condition first fields) =>
      test == condition && target == first && decide (4 ≤ fields.length) &&
        (List.range fields.length).all (fun i =>
          match fields[i]? with
          | some (f, t) =>
            let dst := first + i
            let lane : Op := .listSelect condition dst t f
            listSelectInputs condition dst t f && original[pc+i]? == some lane &&
              (i == 0 || prepared[pc+i]? == some lane)
          | none => false)
    | result => result == some (.listSelect test target yes no)

/-- Preparation may batch straight instructions but does not rewrite the
explicit branches of the original prefix. -/
def originalBounded (w : Witness) (pc : Nat) : Bool :=
  match w.original[pc]? with
  | some .advance =>
    match w.prepared[pc]? with
    | some .advance | some (.select _) => true
    | _ => false
  | some (.listPack target sources .generic) => packPreserved target sources w.prepared[pc]?
  | some (.rowColumn kind target sources) =>
    columnPreserved w.original w.prepared pc kind target sources
  | some (.listSelect test target yes no) =>
    listSelectPreserved w.original w.prepared pc test target yes no
  | some (.listAlias target source) => w.prepared[pc]? == some (.listAlias target source)
  | some (.jump target) =>
    decide (pc < target ∧ target ≤ w.leave ∧ w.prepared[pc]? = some (.jump target))
  | some (.unless target) =>
    decide (pc < target ∧ target ≤ w.leave ∧ w.prepared[pc]? = some (.unless target))
  | _ => false

def before (w : Witness) := (List.range (w.leave - w.entry)).map (w.entry + ·)

def check (w : Witness) : Bool :=
  decide (w.entry ≤ w.leave ∧ w.leave < w.target ∧ w.target ≤ w.prepared.length ∧
    w.original[w.leave]? = some .pending ∧
    w.prepared[w.leave]? = some (.jump w.target) ∧ owns w = true ∧ w.target = w.original.length) &&
  (before w).all (fun pc => originalBounded w pc && bounded w pc)

theorem check_exact {w : Witness} (ok : check w = true) :
    (w.entry ≤ w.leave ∧ w.leave < w.target ∧ w.target ≤ w.prepared.length ∧
      w.original[w.leave]? = some .pending ∧ w.prepared[w.leave]? = some (.jump w.target) ∧ owns w = true ∧ w.target = w.original.length) ∧
    ∀ pc, w.entry ≤ pc → pc < w.leave →
      originalBounded w pc = true ∧ bounded w pc = true := by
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
    exact ⟨pc+1, by simp [next, hint], by omega, ok⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨pc+1, by simp [next, hint], by omega, ok⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨pc+1, by simp [next, hint], by omega, ok⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨pc+1, by simp [next, hint], by omega, ok⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨_, by simp [next, hint], by omega, ok.2⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨_, by simp [next, hint], by omega, ok.2⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨_, by simp [next, hint], ok.1, ok.2⟩
  · simp only [decide_eq_true_eq] at ok
    exact ⟨pc+1, by simp [next, hint], by omega, by omega⟩
  · contradiction

/-- Every branch, not just the fallthrough, is bounded by the owned exit. -/
theorem bounded_successor {w : Witness} {pc dest : Nat} (ok : bounded w pc = true)
    (move : dest ∈ successors w.prepared pc) : pc < dest ∧ dest ≤ w.leave := by
  unfold bounded at ok
  split at ok <;> rename_i hint <;>
    simp [successors, next, hint] at move <;> simp at ok <;> omega

/-- A continuing outer dispatch records this next PC. Terminal failure
makes no further move. At the scope endpoint the activation ends. -/
inductive Execution (tape : List Op) (start finish : Nat) : Nat → Nat → Prop where
  | entry : Execution tape start finish 0 start
  | step {count pc dest : Nat} : Execution tape start finish count pc → pc ≠ finish →
      dest ∈ successors tape pc → Execution tape start finish (count + 1) dest

abbrev Seen (w : Witness) := Execution w.prepared w.entry w.target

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
    · obtain ⟨growing, bound⟩ :=
        bounded_successor (beforeRule pc (by omega) beforeLeave).2 move
      exact Or.inl ⟨by omega, bound⟩
    · have last : dest = w.target := by
        simpa [successors, next, atLeave, facts.2.2.2.2.1] using move
      exact Or.inr ⟨last, by omega⟩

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

namespace Cut

/-- A sparse cut for an exhaustive choice with several owned returns.
Live positions need not be contiguous: the skip emitted after a
returning arm can never be reached on that arm. -/
structure Witness where
  entry : Nat
  last : Nat
  target : Nat
  owner : Nat
  exits : List Nat
  live : List Nat
  labels : List (List Nat)
  original : List Op
  prepared : List Op

def ownsAt (w : Witness) (pc : Nat) : Bool :=
  decide (w.entry ≤ pc ∧ pc ≤ w.last ∧ w.original[pc]? = some .pending ∧
    w.prepared[pc]? = some (.jump w.target)) &&
  (List.range w.labels.length).all (fun label =>
    label == w.owner || !((w.labels[label]?).any (·.contains pc)))

/-- Only straight lanes can be batched. An optimized step therefore
cannot batch across an owned exit even if it lands in the live cut. -/
def preserves (w : Witness) (pc : Nat) : Bool :=
  match w.original[pc]?, w.prepared[pc]? with
  | some .advance, some .advance | some .listLength, some .listLength => true
  | some (.listPack target sources .generic), after => packPreserved target sources after
  | some (.rowColumn kind target sources), _ => columnPreserved w.original w.prepared pc kind target sources
  | some (.listSelect test target yes no), _ =>
    listSelectPreserved w.original w.prepared pc test target yes no
  | some (.listAlias target source), some (.listAlias dst src) => target == dst && source == src
  | some .advance, some (.select width) =>
    decide (0 < width) &&
    (List.range width).all (fun i => w.original[pc+i]? == some .advance)
  | some (.unless before), some (.unless after)
  | some (.jump before), some (.jump after) => before == after
  | _, _ => false

def admitted (w : Witness) (pc : Nat) : Bool :=
  decide (w.entry ≤ pc ∧ pc ≤ w.last) &&
  if w.exits.contains pc then true else
    preserves w pc && !(successors w.prepared pc).isEmpty &&
      (successors w.prepared pc).all (fun dest => decide (pc < dest ∧ dest ∈ w.live))

def check (w : Witness) : Bool :=
  decide (w.last < w.target ∧ w.target ≤ w.prepared.length ∧
    w.target = w.original.length ∧ w.labels[w.owner]? = some w.exits ∧
    w.exits.getLast? = some w.last ∧ w.entry ∈ w.live) &&
  w.exits.all (ownsAt w) && w.live.all (admitted w)

private theorem checked_entry {w : Witness} (ok : check w = true) : w.entry ∈ w.live := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  exact ok.1.1.2.2.2.2.2

private theorem live_bounds {w : Witness} (ok : check w = true)
    {pc : Nat} (active : pc ∈ w.live) : w.entry ≤ pc ∧ pc ≤ w.last := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at ok
  exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (ok.2 pc active)).1

theorem step {w : Witness} (ok : check w = true) {pc dest : Nat}
    (active : pc ∈ w.live) (move : dest ∈ successors w.prepared pc) :
    (pc < dest ∧ dest ∈ w.live) ∨ (pc ∈ w.exits ∧ dest = w.target) := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at ok
  by_cases terminal : pc ∈ w.exits
  · have checked := ok.1.2 pc terminal
    simp only [ownsAt, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
    have jump := checked.1.2.2.2
    exact Or.inr ⟨terminal, by simpa [successors, next, jump] using move⟩
  · have admissible := ok.2 pc active
    simp only [admitted, List.contains_iff_mem, ite_eq_right terminal,
      Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at admissible
    exact Or.inl (admissible.2.2 dest move)

/-- Every continuing outer dispatch lies in the cut until an actual
owned exit jumps to the common endpoint. Earlier failure is allowed. -/
theorem ranked {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Execution w.prepared w.entry w.target count pc) :
    (w.entry + count ≤ pc ∧ pc ∈ w.live) ∨
      (pc = w.target ∧ w.entry + count ≤ w.last + 1) := by
  induction execution with
  | entry => exact Or.inl ⟨by omega, checked_entry checked⟩
  | @step count pc dest _ notDone move ih =>
    obtain ⟨lower, active⟩ := ih.resolve_right (fun done => notDone done.1)
    rcases step checked active move with ⟨forward, nextLive⟩ | ⟨_, exactTarget⟩
    · exact Or.inl ⟨by omega, nextLive⟩
    · have bound := (live_bounds checked active).2
      exact Or.inr ⟨exactTarget, by omega⟩

theorem no_fallthrough {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Execution w.prepared w.entry w.target count pc) :
    (w.entry ≤ pc ∧ pc ≤ w.last) ∨ pc = w.target := by
  rcases ranked checked execution with ⟨_, active⟩ | ⟨done, _⟩
  · exact Or.inl (live_bounds checked active)
  · exact Or.inr done

theorem dispatch_bound {w : Witness} (checked : check w = true) {count pc : Nat}
    (execution : Execution w.prepared w.entry w.target count pc) :
    count ≤ w.last - w.entry + 1 := by
  rcases ranked checked execution with ⟨lower, active⟩ | ⟨_, lower⟩
  · have bound := (live_bounds checked active).2
    omega
  · omega

end Cut

end Yulang.UnifiedInference.SubHandler.StrictExitPrefix
