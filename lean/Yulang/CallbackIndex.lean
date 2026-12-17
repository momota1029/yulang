import Yulang.CallbackStep
import Yulang.CallbackClosure
import Yulang.VisitIndex

/-!
Check one entire invocation of Graph::callback_boundaries. Each start
contains an arrow, declaration bound, returned rows, marked heads and
reported seeds. Each first visit contains the raw state, Glob flag,
marked returns, arguments, reported successors and local cut requests.
The checker assigns the compact numbers itself. The marked scans,
call results, Glob flags and the list of parameter sites remain inputs.
-/
namespace Yulang.CallbackIndex

open BoundaryShape (Arrow)
open CallbackStep (State Mark Argument Selected Active Successor)
open CallbackClosure (Cut)

abbrev SeedReport := Arrow × Nat × List Nat × List Mark × List State
abbrev Payload := Bool × List Mark × List Argument × List State × List (Arrow × Nat)
abbrev StepReport := State × Payload

private def seedOK : SeedReport → Bool
  | (a, d, rows, heads, states) => CallbackStep.checkSeeds a d rows heads states

private def stepOK : StepReport → Bool
  | (s, glob, results, args, succ, requests) =>
    CallbackStep.checkStep s glob results args succ requests

private def roots (starts : List SeedReport) :=
  starts.flatMap fun (_, _, _, _, states) => states

private def successors (p : Payload) := p.2.2.2.1

private def numbered (visits : List StepReport) :=
  visits.map fun r => ((successors r.2).map (visits.map Prod.fst).idxOf, r.2.2.2.2.2)

def check (starts : List SeedReport) (visits : List StepReport) (cuts : List Cut) : Bool :=
  starts.all seedOK && visits.all stepOK && decide (visits.map Prod.fst).Nodup &&
    CallbackClosure.check ((roots starts).map (visits.map Prod.fst).idxOf) (numbered visits) cuts

/-- Paths use the selection and crossing rules on the marked scans.
The reported seeds, successors and requests are not used as edges. -/
inductive Reached (starts : List SeedReport) (visits : List StepReport) : State → Prop
  | seed {a d rows heads states q} :
      (a, d, rows, heads, states) ∈ starts → Selected (rows = []) heads q →
      Reached starts visits (q.2.2, q, a.2.1, d)
  | step {s glob results args succ requests t} :
      Reached starts visits s → (s, glob, results, args, succ, requests) ∈ visits →
      Successor s (Selected False results) (fun f x => ∃ xs, Active results args f xs ∧ x ∈ xs) t →
      Reached starts visits t

def Requested (starts : List SeedReport) (visits : List StepReport) (f : Arrow) (owner : Nat) :=
  ∃ s results args succ requests, Reached starts visits s ∧
    (s, false, results, args, succ, requests) ∈ visits ∧ owner = s.1 ∧ ∃ xs, Active results args f xs

variable {starts : List SeedReport} {visits : List StepReport} {cuts : List Cut}

/-- Recover each individual premise for the scan and call path theorems. -/
theorem reports_of_check (h : check starts visits cuts = true) :
    (∀ a d rows heads states, (a, d, rows, heads, states) ∈ starts →
      CallbackStep.checkSeeds a d rows heads states = true) ∧
    (∀ s glob results args succ req, (s, glob, results, args, succ, req) ∈ visits →
      CallbackStep.checkStep s glob results args succ req = true) := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  exact ⟨fun _ _ _ _ _ mem => h.1.1.1 _ mem, fun _ _ _ _ _ _ mem => h.1.1.2 _ mem⟩

private theorem numbered_next (visits : List StepReport) :
    CallbackClosure.next (numbered visits) = VisitIndex.next visits successors := by
  funext i
  unfold CallbackClosure.next numbered VisitIndex.next
  rw [List.getElem?_map]
  cases visits[i]? <;> rfl

theorem nodup_of_check (h : check starts visits cuts = true) :
    (visits.map Prod.fst).Nodup ∧ (cuts.map Prod.fst).Nodup := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨h.1.2, CallbackClosure.nodup_of_check h.2⟩

theorem visits_of_check (h : check starts visits cuts = true) (s : State) :
    s ∈ visits.map Prod.fst ↔ Reached starts visits s := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨initial, localSteps⟩, nd⟩, closure⟩ := h
  have complete := CallbackClosure.visits_of_check closure
  rw [numbered_next, show (numbered visits).length = visits.length from List.length_map _] at complete
  rw [VisitIndex.visits_iff successors nd complete]
  constructor
  · intro path
    induction path with
    | seed mem =>
      obtain ⟨⟨a, d, rows, heads, states⟩, present, hit⟩ := List.mem_flatMap.mp mem
      obtain ⟨q, selected, rfl⟩ := (CallbackStep.seeds_exact (initial _ present) _).mp hit
      exact .seed present selected
    | step _ link ih =>
      obtain ⟨⟨glob, results, args, succ, req⟩, present, hit⟩ := link
      exact .step ih present (((CallbackStep.step_exact (localSteps _ present)).1 _).mp hit)
  · intro path
    induction path with
    | seed present selected =>
      exact .seed (List.mem_flatMap.mpr ⟨_, present,
        (CallbackStep.seeds_exact (initial _ present) _).mpr ⟨_, selected, rfl⟩⟩)
    | step _ present edge ih =>
      exact .step ih ⟨_, present, ((CallbackStep.step_exact (localSteps _ present)).1 _).mpr edge⟩

private theorem requested_iff (h : check starts visits cuts = true) (f : Arrow) (owner : Nat) :
    CallbackClosure.Requested ((roots starts).map (visits.map Prod.fst).idxOf)
      (numbered visits) f owner ↔ Requested starts visits f owner := by
  have reached := visits_of_check h
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  have localSteps := h.1.1.2
  simp only [CallbackClosure.Requested, ← CallbackClosure.visits_of_check h.2]
  simp only [numbered, List.length_map, List.getElem?_map]
  constructor
  · rintro ⟨i, hi, hit⟩
    rw [List.getElem?_eq_getElem hi] at hit
    have mem := List.getElem_mem hi
    rcases eq : visits[i] with ⟨s, glob, results, args, succ, req⟩
    rw [eq] at hit mem
    obtain ⟨rfl, own, active⟩ :=
      ((CallbackStep.step_exact (localSteps _ mem)).2 f owner).mp hit
    exact ⟨s, results, args, succ, req, (reached s).mp (List.mem_map_of_mem mem), mem, own, active⟩
  · rintro ⟨s, results, args, succ, req, _, mem, own, active⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi, eq]
    exact ((CallbackStep.step_exact (localSteps _ mem)).2 f owner).mpr ⟨rfl, own, active⟩

theorem exact_of_check (h : check starts visits cuts = true) (f : Arrow) (owner : Nat) :
    (∃ os, (f, os) ∈ cuts ∧ owner ∈ os) ↔ Requested starts visits f owner :=
  (CallbackClosure.exact_of_check (Bool.and_eq_true_iff.mp h).2 f owner).trans
    (requested_iff h f owner)

theorem cuts_of_check (h : check starts visits cuts = true) (f : Arrow) :
    f ∈ cuts.map Prod.fst ↔ ∃ owner, Requested starts visits f owner := by
  rw [CallbackClosure.cuts_of_check (Bool.and_eq_true_iff.mp h).2]
  simp only [requested_iff h]

theorem owners_of_check (h : check starts visits cuts = true) {f : Arrow} {owners : List Nat}
    (mem : (f, owners) ∈ cuts) :
    owners ≠ [] ∧ owners.Pairwise (· < ·) ∧ owners.Nodup ∧
      ∀ owner, owner ∈ owners ↔ Requested starts visits f owner := by
  simpa only [requested_iff h] using
    CallbackClosure.owners_of_check (Bool.and_eq_true_iff.mp h).2 mem

theorem permitted_of_check (h : check starts visits cuts = true) {f : Arrow} {owners : List Nat}
    (mem : (f, owners) ∈ cuts) (contracts : ExitTable.Contracts) (src parent : Nat) :
    ExitTable.Permitted contracts src parent owners ↔
      ExitTable.Allows contracts parent src True ∧
      ∀ owner, Requested starts visits f owner → ExitTable.Allows contracts parent owner False := by
  simpa only [requested_iff h] using
    CallbackClosure.permitted_of_check (Bool.and_eq_true_iff.mp h).2 mem contracts src parent

end Yulang.CallbackIndex
