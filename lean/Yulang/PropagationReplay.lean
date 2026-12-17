import Yulang.ExitTable
import Yulang.VisitIndex

/-!
Recheck a complete call to Graph::propagate using source row IDs and
(parent, operation) keys. No table of numbered edges, resolved permission
bits or bypass decisions is needed as input. Reverse the original inclusion
constraints only on rows demanded by a visit. The checker also compares the
observable return of protected_exits and the final visible multiset.
-/
namespace Yulang.PropagationReplay
open ExitTable (Cell Write Contracts Last Permitted)
open VisitIndex (RawReach)

abbrev Stamp := Nat × Nat × Nat
abbrev Edges := List (Nat × List Nat)
abbrev Conversion := Stamp × Stamp

-- A present result, including an empty list, skips the local observer.
def skip (cells : List Cell) (grants : Contracts) (t : Stamp) : Option (List Nat) := do
  let (ts, os) ← cells.lookup t.1
  if ExitTable.grant grants t.2.1 (!os.isEmpty) t.1 &&
      os.all (ExitTable.grant grants t.2.1 false)
    then none
    else some ts

def Exposed (writes : List Write) (grants : Contracts) (handled : List Stamp) (t : Stamp) : Prop :=
  t ∉ handled ∧ ∀ ts os, Last writes t.1 ts os → Permitted grants t.1 t.2.1 os

def Edge (rows : Edges) (handled : List Stamp) (conversions : List Conversion)
    (writes : List Write) (grants : Contracts) (t u : Stamp) : Prop :=
  (Exposed writes grants handled t ∧
    ((∃ inputs, (u.1, inputs) ∈ rows ∧ t.1 ∈ inputs ∧ u.2 = t.2) ∨
      conversions.lookup t = some u)) ∨
  (t ∉ handled ∧ ∃ ts os, Last writes t.1 ts os ∧ ¬Permitted grants t.1 t.2.1 os ∧
    u.1 ∈ ts ∧ u.2 = t.2)

def successors (rows : Edges) (handled : List Stamp) (conversions : List Conversion)
    (cells : List Cell) (grants : Contracts) (t : Stamp) : List Stamp :=
  if handled.contains t then [] else
    match skip cells grants t with
    | some ts => ts.map (·, t.2)
    | none =>
      (rows.filterMap fun (j, xs) => if xs.contains t.1 then some (j, t.2) else none) ++
        (conversions.lookup t).toList

def shown (cells : List Cell) (grants : Contracts) (handled : List Stamp) (t : Stamp) : Bool :=
  !handled.contains t && (skip cells grants t).isNone

variable {cells : List Cell} {writes : List Write} {grants : Contracts}
    {rows : Edges} {handled : List Stamp} {conversions : List Conversion}
    {seeds order visible : List Stamp} {observed : List (Option (List Nat))}

theorem skip_iff (h : ExitTable.check writes cells = true) (t : Stamp) (ts : List Nat) :
    skip cells grants t = some ts ↔
      ∃ os, Last writes t.1 ts os ∧ ¬Permitted grants t.1 t.2.1 os := by
  simp only [← ExitTable.lookup_of_check h, skip]
  rcases cells.lookup t.1 with _ | ⟨targets, os⟩
  · simp
  · simp [Permitted, ExitTable.grant_iff, List.all_eq_true]
    grind

theorem shown_iff (h : ExitTable.check writes cells = true) (t : Stamp) :
    shown cells grants handled t = true ↔ Exposed writes grants handled t := by
  simp [shown, Exposed, Option.eq_none_iff_forall_not_mem, skip_iff h]

theorem successors_iff (h : ExitTable.check writes cells = true) (t u : Stamp) :
    u ∈ successors rows handled conversions cells grants t ↔
      Edge rows handled conversions writes grants t u := by
  unfold successors Edge
  simp only [← shown_iff h, shown]
  by_cases blocked : t ∈ handled
  · simp [blocked]
  have eq : (∃ ts os, Last writes t.1 ts os ∧ ¬Permitted grants t.1 t.2.1 os ∧
      u.1 ∈ ts ∧ u.2 = t.2) ↔
      ∃ ts, skip cells grants t = some ts ∧ u.1 ∈ ts ∧ u.2 = t.2 := by
    simp only [skip_iff h]
    grind
  rw [eq]
  rcases u with ⟨j, k⟩
  rcases e : skip cells grants t with _ | ts
  · simp [blocked, List.mem_filterMap]
    grind
  · simp [blocked, List.mem_map, eq_comm]
    grind

/-- Distinct first visits in raw coordinates. Index only the finite search
order. Any unvisited seed or successor gets an out-of-range index. -/
def check (rows : Edges) (handled : List Stamp) (conversions : List Conversion)
    (writes : List Write) (cells : List Cell) (grants : Contracts)
    (seeds order visible : List Stamp) (observed : List (Option (List Nat))) : Bool :=
  let next := successors rows handled conversions cells grants
  let records := order.map fun t => (t, next t)
  ExitTable.check writes cells &&
    decide order.Nodup &&
    ReachCertificate.check (VisitIndex.next records id) (seeds.map order.idxOf)
      (List.range order.length) &&
    visible.isPerm (order.filter (shown cells grants handled)) &&
    observed == order.map (skip cells grants)

theorem exact_of_check
    (checked : check rows handled conversions writes cells grants seeds order visible observed = true) :
    (∀ t, t ∈ order ↔ RawReach seeds (Edge rows handled conversions writes grants) t) ∧
    (∀ t, t ∈ visible ↔ RawReach seeds (Edge rows handled conversions writes grants) t ∧
      Exposed writes grants handled t) ∧
    visible.Nodup ∧
    (∀ (i : Nat) (t : Stamp), order[i]? = some t → ∀ ts, observed[i]? = some (some ts) ↔
      ∃ os, Last writes t.1 ts os ∧ ¬Permitted grants t.1 t.2.1 os) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨valid, nd⟩, trace⟩, perm⟩, obs⟩ := checked
  let f := successors rows handled conversions cells grants
  let records := order.map fun t => (t, f t)
  have same : records.map Prod.fst = order := by simp [records, Function.comp_def]
  have length : records.length = order.length := List.length_map _
  have reached (t : Stamp) : t ∈ order ↔ RawReach seeds
      (fun s u => ∃ b, (s,b) ∈ records ∧ u ∈ id b) t := by
    rw [← same]
    apply VisitIndex.visits_iff id (by rwa [same])
    intro i
    rw [length, same, ← List.mem_range]
    exact ReachCertificate.exact_of_check trace i
  have seen (t : Stamp) : t ∈ order ↔ RawReach seeds (Edge rows handled conversions writes grants) t := by
    constructor
    · intro mem
      replace mem := (reached t).mp mem
      induction mem with
      | seed h => exact .seed h
      | step path edge ih =>
        simp only [records, List.mem_map, Prod.mk.injEq, id_eq] at edge
        obtain ⟨_, ⟨_, _, rfl, rfl⟩, give⟩ := edge
        exact .step ih ((successors_iff valid _ _).mp give)
    · intro path
      induction path with
      | seed h => exact (reached _).mpr (.seed h)
      | @step s u _ edge ih =>
        apply (reached _).mpr
        exact .step ((reached s).mp ih)
          ⟨f s, List.mem_map.mpr ⟨s, ih, rfl⟩, (successors_iff valid s u).mpr edge⟩
  exact ⟨seen, fun t => by rw [perm.mem_iff, List.mem_filter, seen, shown_iff valid],
    perm.symm.nodup (nd.sublist List.filter_sublist),
    fun i t atIndex ts => by simp [obs, List.getElem?_map, atIndex, skip_iff valid]⟩

end Yulang.PropagationReplay
