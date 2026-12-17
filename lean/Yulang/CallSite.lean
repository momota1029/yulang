import Yulang.CallEmission

/-!
A single ordinary Graph::call at its source ports. The snapshots identify
the same callee before and after callable. With a cast table, the choice
made by expected and its internal constraints are supplied, not derived.
The delta starts after expected. An early result records an obligation
for finish_results, without assuming its eventual resolution.
-/
namespace Yulang.CallSite
open BoundaryShape (Arrow)
open CallEmission (Link Site)

structure Source where
  f : Nat
  x : Nat
  arg : Option Nat
  now : Nat
  old : Option Arrow
  ports : Nat
  rows : Nat
  hasCasts : Bool

structure Resolved where
  needs : Bool
  arrow : Arrow
  checked : Nat
  ports : Nat
  rows : Nat
  action : Option Nat

structure Delta where
  afterRows : Nat
  flow : List Link
  edges : List Link
  calls : List Site

/-- Value and Empty both reuse the output port. -/
inductive Kind where
  | ordinary
  | pending
  | returnsEmpty
  deriving DecidableEq

structure Result where
  kind : Kind
  value : Nat
  afterPorts : Nat
  early : List Link
  lists : List (Nat × Nat × Bool)

def callee (s : Source) : Arrow :=
  s.old.getD (s.ports, s.ports + 1, s.rows)

def portCount (s : Source) : Nat := if s.old.isSome then s.ports else s.ports + 2
def rowCount (s : Source) : Nat := if s.old.isSome then s.rows else s.rows + 1

private def checkSource (s : Source) : Bool :=
  decide (s.f < s.ports) && decide (s.x < s.ports) && decide (s.now < s.rows) &&
  s.arg.all (fun i => decide (i < s.rows)) &&
  s.old.all (fun a => decide (a.1 < s.ports ∧ a.2.1 < s.ports ∧ a.2.2 < s.rows))

private def checkResolution (s : Source) (r : Resolved) (kind : Kind) : Bool :=
  r.needs && r.arrow == callee s && r.rows == rowCount s &&
  ((r.checked == s.x && r.ports == portCount s) ||
    (s.hasCasts && r.checked == (callee s).1 && decide (portCount s ≤ r.ports))) &&
  (s.old.isSome || (r.action.isNone && decide (kind = .ordinary)))

private def checkResult (output ports : Nat) (t : Result) : Bool :=
  match t.kind with
  | .ordinary =>
    t.value == output && t.afterPorts == ports && t.early == [] && t.lists == []
  | .pending =>
    t.value == ports && t.afterPorts == ports + 1 &&
    t.early == [(output, ports)] && t.lists == []
  | .returnsEmpty =>
    t.value == ports + 1 && t.afterPorts == ports + 2 &&
    t.early == [] && t.lists == [(ports + 1, ports, true)]

def check (s : Source) (r : Resolved) (d : Delta) (t : Result) : Bool :=
  checkSource s && checkResolution s r t.kind &&
  CallEmission.check r.arrow r.checked s.arg r.action s.now r.rows d.afterRows d.flow d.edges d.calls &&
  checkResult r.arrow.2.1 r.ports t

def Valid (s : Source) : Prop :=
  s.f < s.ports ∧ s.x < s.ports ∧ s.now < s.rows ∧
  (∀ i, s.arg = some i → i < s.rows) ∧
  (∀ a, s.old = some a → a.1 < s.ports ∧ a.2.1 < s.ports ∧ a.2.2 < s.rows)

def Installed (s : Source) (r : Resolved) (kind : Kind) : Prop :=
  r.needs = true ∧ r.arrow = callee s ∧ r.rows = rowCount s ∧
  ((r.checked = s.x ∧ r.ports = portCount s) ∨
    (s.hasCasts = true ∧ r.checked = (callee s).1 ∧ portCount s ≤ r.ports)) ∧
  (s.old = none → r.action = none ∧ kind = .ordinary)

def Produced (output ports : Nat) (t : Result) : Prop :=
  match t.kind with
  | .ordinary => t.value = output ∧ t.afterPorts = ports ∧ t.early = [] ∧ t.lists = []
  | .pending => t.value = ports ∧ t.afterPorts = ports + 1 ∧
    t.early = [(output, ports)] ∧ t.lists = []
  | .returnsEmpty => t.value = ports + 1 ∧ t.afterPorts = ports + 2 ∧
    t.early = [] ∧ t.lists = [(ports + 1, ports, true)]

variable {s : Source} {r : Resolved} {d : Delta} {t : Result}

private theorem installed_of_check (h : checkResolution s r t.kind = true) :
    Installed s r t.kind := by
  simp only [checkResolution, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq,
    decide_eq_true_eq, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none, and_assoc] at h
  obtain ⟨needs, arrow, rows, choice, fresh⟩ := h
  exact ⟨needs, arrow, rows, choice, fun empty => fresh.resolve_left (fun ne => ne empty)⟩

private theorem produced_of_check {output ports : Nat} (h : checkResult output ports t = true) :
    Produced output ports t := by
  unfold checkResult at h
  unfold Produced
  cases kind : t.kind <;> simpa only [kind, Bool.and_eq_true_iff, beq_iff_eq, and_assoc] using h

/-- In the absence of a cast table the actual source argument is the
checked value. Otherwise the checker is relative to the supplied choice. -/
def argument (s : Source) (r : Resolved) : Nat := if s.hasCasts then r.checked else s.x

private theorem delta_checked (h : check s r d t = true) :
    CallEmission.check (callee s) (argument s r) s.arg r.action s.now (rowCount s)
      d.afterRows d.flow d.edges d.calls = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨_, ready⟩, delta⟩, _⟩ := h
  obtain ⟨_, arrow, rows, choice, _⟩ := installed_of_check ready
  have arg : r.checked = argument s r := by
    unfold argument
    split
    · rfl
    · exact (choice.resolve_right (by simp [*])).1
  rwa [arrow, rows, arg] at delta

theorem exact_of_check (h : check s r d t = true) :
    Valid s ∧ Installed s r t.kind ∧
    CallEmission.Emitted (callee s) (argument s r) s.arg r.action s.now (rowCount s)
      d.afterRows d.flow d.edges d.calls ∧ Produced (callee s).2.1 r.ports t := by
  have emitted := CallEmission.exact_of_check (delta_checked h)
  simp only [check, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨source, ready⟩, _⟩, result⟩ := h
  have installed := installed_of_check ready
  rw [installed.2.1] at result
  refine ⟨?_, installed, emitted, produced_of_check result⟩
  simpa only [Valid, checkSource, Bool.and_eq_true_iff, decide_eq_true_eq,
    Option.all_eq_true, and_assoc] using source

/-- The row assignment already interprets the callee's latent row, including
one just allocated by materialize. Only a fresh consumer may require extension.
This connects the result and its outstanding obligations to the same call. -/
theorem solutions_iff {Key : Type u} (h : check s r d t = true)
    {sub : Nat → Nat → Prop} (refl : ∀ i, sub i i) (rows : Nat → Key → Prop) :
    Valid s ∧ Installed s r t.kind ∧ Produced (callee s).2.1 r.ports t ∧
    ((∃ extended, (∀ i < rowCount s, extended i = rows i) ∧
      CallEmission.Solves sub extended d.flow d.edges) ↔
      CallEmission.Applies sub rows (callee s) (argument s r) s.arg r.action s.now) := by
  obtain ⟨valid, installed, _, result⟩ := exact_of_check h
  exact ⟨valid, installed, result, CallEmission.solutions_iff (delta_checked h) refl rows⟩

end Yulang.CallSite
