import Yulang.GeneralDeclarativeI65I74G04EntryExistence560

namespace Yulang.GeneralDeclarativeI65.I72.Producer479
open RetainedFull445 (FullProblem)
open ObservationAlternatives473 (Place Positions oldPosition graphOf checkAlternatives readAlternatives)
open LiteralVisits473 (GuardedObservationInput accepted_observation_yields_all_input_guards)
open TypedRootSafety482 (AllRootSafe)
open QuotientObservation471 (ReturnsUpToEquality createCone checkCone checked_cone_exact
  constructPartition cone embedded path_at_cone_point created_cone_exact
  every_complete_graph_has_a_finite_partition quotient_cycle_iff_returns_up_to_equality
  cone_cycle_iff_ambient_at_the_actual_site replay replayCone safe_replay_exact positive_replay_exact)
open CommonRoleGraphBisimulation (checkBisimulation check_bisimulation_exact)

/-- Rebuild the reachable cone and its finite quotient at the named old
coordinate. The input has no additional checkpoint or proposition field. -/
def canonicalSignedRootBit560 (s : GeneralDeclarativeI65.State) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (site : Fin n) : Option Bool :=
  let g := graphOf s pos
  let scope := createCone g site
  if exactScope : checkCone g site scope = true then
    let closes := (checked_cone_exact.mp exactScope).2.2.1
    readAlternatives s pos rel site scope (constructPartition (cone scope) closes)
  else none

theorem canonical_signed_root_bit_exact560
    (s : GeneralDeclarativeI65.State) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (site : Fin n) (bit : Bool) :
    canonicalSignedRootBit560 s pos rel site = some bit ↔
      GuardedObservationInput s pos rel site ∧
        (bit = true ↔ ReturnsUpToEquality (graphOf s pos) site) := by
  let g := graphOf s pos
  let scope := createCone g site
  constructor
  · intro ran
    change (if h : checkCone g site scope = true then
        readAlternatives s pos rel site scope
          (constructPartition (cone scope) (checked_cone_exact.mp h).2.2.1)
      else none) = some bit at ran
    split at ran
    · exact ⟨accepted_observation_yields_all_input_guards ran,
        (ObservationAlternatives473.all_actual_alternatives_have_a_real_bisimilar_source_coordinate ran).1⟩
    · cases ran
  · rintro ⟨guard, sign⟩
    obtain ⟨labels, coords, bisim, ends, inside, closed⟩ := guard
    have shape := created_cone_exact (g := g) (root := site) closed
    have checked : checkCone g site scope = true := checked_cone_exact.mpr shape
    let q := constructPartition (cone scope) (checked_cone_exact.mp checked).2.2.1
    have exactQ : QuotientObservation471.ExactPartition (cone scope) q :=
      every_complete_graph_has_a_finite_partition (checked_cone_exact.mp checked).2.2.1
    have cycleIff := (quotient_cycle_iff_returns_up_to_equality exactQ scope.site).trans
      (cone_cycle_iff_ambient_at_the_actual_site shape)
    have bitReplay : replay (cone scope) scope.site q = some bit := by
      cases bit with
      | false =>
        exact safe_replay_exact.mpr ⟨exactQ, fun yes =>
          Bool.false_ne_true (sign.mpr (cycleIff.mp yes))⟩
      | true => exact positive_replay_exact.mpr ⟨exactQ, cycleIff.mpr (sign.mp rfl)⟩
    have scan : (List.finRange _).all
        (fun j => checkAlternatives s pos rel (embedded scope j)) = true := by
      apply List.all_eq_true.mpr
      intro j _
      apply inside
      change FiniteWorklist.Path (CommonRoleRegularGraph.successors g) site
        ((Vector.ofFn (QuotientObservation471.reachableNames g site).get)[j.val])
      simpa using (path_at_cone_point (g := g) (root := site) j)
    have relEnds : rel.all
        (fun (a, b) => checkAlternatives s pos rel a && checkAlternatives s pos rel b) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨a, b⟩ seen
      exact Bool.and_eq_true_iff.mpr (ends a b seen)
    have relation : checkBisimulation (graphOf s pos) rel = true :=
      (check_bisimulation_exact ..).mpr bisim
    have checkedHere : checkCone (graphOf s pos) site scope = true := checked
    have read : readAlternatives s pos rel site scope q = some bit := by
      simpa [readAlternatives, labels, coords, relation, scan, relEnds, replayCone, checkedHere]
        using bitReplay
    change (if h : checkCone g site scope = true then
        readAlternatives s pos rel site scope
          (constructPartition (cone scope) (checked_cone_exact.mp h).2.2.1)
      else none) = some bit
    rw [dite_eq_left checked]
    exact read

theorem canonical_signed_root_safe_exact560
    (s : GeneralDeclarativeI65.State) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (site : Fin n) :
    canonicalSignedRootBit560 s pos rel site = some false ↔
      GuardedObservationInput s pos rel site ∧ ¬ ReturnsUpToEquality (graphOf s pos) site := by
  rw [canonical_signed_root_bit_exact560]
  simp

/-- Original order and length of request arguments are checked exactly. -/
def allCanonicalSignedRoots560 (s : GeneralDeclarativeI65.State) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) : List Nat → List (Fin n) → Bool
  | [], [] => true
  | lower :: rest, site :: next =>
      decide (oldPosition pos site = .logical lower) &&
        decide (canonicalSignedRootBit560 s pos rel site = some false) &&
        allCanonicalSignedRoots560 s pos rel rest next
  | _, _ => false

theorem all_canonical_signed_roots_exact560
    (s : GeneralDeclarativeI65.State) {n : Nat}
    (pos : Positions n) (rel : List (Fin n × Fin n)) (lowers : List Nat) (roots : List (Fin n)) :
    allCanonicalSignedRoots560 s pos rel lowers roots = true ↔
      AllRootSafe s pos lowers roots ∧ ∀ site ∈ roots, GuardedObservationInput s pos rel site := by
  induction lowers generalizing roots with
  | nil => cases roots <;> simp [allCanonicalSignedRoots560, AllRootSafe]
  | cons a tail ih =>
    cases roots with
    | nil => simp [allCanonicalSignedRoots560, AllRootSafe]
    | cons i rest =>
      constructor
      · intro checked
        have ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp checked
        have ⟨same, safe⟩ := Bool.and_eq_true_iff.mp first
        obtain ⟨guard, noReturn⟩ := (canonical_signed_root_safe_exact560 s pos rel i).mp
          (of_decide_eq_true safe)
        obtain ⟨rs, rg⟩ := (ih rest).mp remaining
        refine ⟨⟨of_decide_eq_true same, noReturn, rs⟩, ?_⟩
        intro j inside
        rcases List.mem_cons.mp inside with rfl | more
        · exact guard
        · exact rg j more
      · rintro ⟨⟨same, noReturn, rs⟩, guards⟩
        have run := (canonical_signed_root_safe_exact560 s pos rel i).mpr
          ⟨guards i (List.mem_cons_self ..), noReturn⟩
        have remaining := (ih rest).mpr
          ⟨rs, fun j found => guards j (List.mem_cons_of_mem _ found)⟩
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true same, decide_eq_true run⟩, remaining⟩

def acceptsSignedRootIndices560 (p : FullProblem) {n : Nat} (pos : Positions n)
    (rel : List (Fin n × Fin n)) (roots : List (Fin n)) : Bool :=
  allCanonicalSignedRoots560 p.old.state.core pos rel
    (p.old.root.demand.arguments.map (fun a => a.lower)) roots

theorem request_signed_root_indices_exact560 (p : FullProblem) {n : Nat} (pos : Positions n)
    (rel : List (Fin n × Fin n)) (roots : List (Fin n)) :
    acceptsSignedRootIndices560 p pos rel roots = true ↔ SignedRootGuard560 p pos rel roots :=
  all_canonical_signed_roots_exact560 _ _ _ _ _

end Yulang.GeneralDeclarativeI65.I72.Producer479
