import Yulang.GeneralDeclarativeI65I74G21CenteredBoundary536
import Yulang.GeneralDeclarativeI65I74G21IndependentProjection535
import Yulang.GeneralDeclarativeI65I74IndependentScopedVisitCoverage487

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (readDescription ReadsDescription)
open GeneralDeclarativeI65.I72.LiteralVisits473 (ReadStep StepWire)
open GeneralDeclarativeI65.I72.Producer479 (Trail)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions readTermAt readNodeAt graphOf)
open GeneralDeclarativeI65.I72.CandidateTape485
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire replay checkPartition partition_check_exact)

theorem old_description_has_no_nonunary_declared_nominal536 {s : State} {key : Nat} {cs : List Expr}
    (nonunary : cs.length ≠ 1) :
    readDescription s (.nominal key cs) = none := by
  cases cs with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => exact False.elim (nonunary rfl)
    | cons b bs => rfl

theorem existing_graph_has_an_unresolved_node_for_an_actual_nonunary_raw_nominal536
    {s : State} {n : Nat} {pos : Positions n} {j : Fin n} {key : Nat} {cs : List Expr}
    (raw : readTermAt s pos j = some (.nominal key cs)) (nonunary : cs.length ≠ 1) :
    graphOf s pos j = .unresolved := by
  have failed := old_description_has_no_nonunary_declared_nominal536 (s:=s) (key:=key) nonunary
  simp [graphOf,readNodeAt,raw,failed]

theorem old_default_unresolved_trivially_has_no_return_without_certifying_native_safety536
    {s : State} {n : Nat} {pos : Positions n} {j : Fin n} {key : Nat} {cs : List Expr}
    (raw : readTermAt s pos j = some (.nominal key cs)) (nonunary : cs.length ≠ 1) :
    ¬ ReturnsUpToEquality (graphOf s pos) j := by
  rintro ⟨child,hit,_,_,_⟩
  simp [successors,existing_graph_has_an_unresolved_node_for_an_actual_nonunary_raw_nominal536
    raw nonunary] at hit

theorem unresolved_legacy_nonunary_node_blocks_every_exact_old_quotient_receipt536
    {s : State} {n : Nat} {pos : Positions n} {j : Fin n} {key : Nat} {cs : List Expr}
    (raw : readTermAt s pos j = some (.nominal key cs)) (nonunary : cs.length ≠ 1)
    (target : Fin n) {k : Nat} (packet : Wire n k) :
    replay (graphOf s pos) target packet = none := by
  have unresolved := existing_graph_has_an_unresolved_node_for_an_actual_nonunary_raw_nominal536 raw nonunary
  have invalid : checkPartition (graphOf s pos) packet ≠ true := fun h =>
    (partition_check_exact.mp h).1 j unresolved
  simp [replay,invalid]

theorem no_old_geometric_step_can_open_that_nonunary_query536
    {s : State} {w : StepWire} {p q raw}
    {key : Nat} {cs : List Expr} (isQuery : q = .nominal key cs) (nonunary : cs.length ≠ 1) :
    ¬ Nonempty (ReadStep s w p q raw) := by
  rintro ⟨step⟩
  have desc := GeneralDeclarativeI65.I72.ObservationSyntax471.description_exact.mpr step.exactQuery
  have none := old_description_has_no_nonunary_declared_nominal536 (s:=s) (key:=key) nonunary
  have failed := (congrArg (readDescription s) isQuery).trans none
  have contradiction := failed.symm.trans desc
  cases contradiction

private theorem same_length_of_paired_lists536 {A B : Type} {r : A → B → Prop} {xs : List A} {ys : List B}
    (h : All₂ r xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem a_successful_nonunary_projection_still_has_no_proper_old_geometric_trail536
    {s : State} {q : Request} {w tape out}
    (ok : projectOriginalMixedHead s q w tape = some out) (nonunary : tape.length ≠ 1)
    {n : Nat} {pos : Positions n} {rel : List (Fin n × Fin n)} {first last : GeneralDeclarativeI65.I72.Producer479.Site s pos}
    (rootQuery : first.query = out) {moves points bit}
    (trail : Trail s pos rel first moves points last bit) :
    moves = [] := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly ok
  have ln := same_length_of_paired_lists536 (checked_projection_operands_equiv_independent_authority.mp a.run)
  cases trail with
  | stop => rfl
  | step hop _ _ _ =>
    exact False.elim (no_old_geometric_step_can_open_that_nonunary_query536
      (rootQuery.trans a.result) (fun h => nonunary (ln.symm.trans h)) ⟨hop.typed⟩)

/-- Giving the old enumerator a well-typed new *query* is not a bridge:
even successful enumeration contains no proper inspected candidate key
at this unsupported parent. This is not a safety result. -/
theorem forced_nonunary_query_cannot_supply_a_signed_key_via_existing_enumerator536
    {s : State} {q : Request} {w tape out}
    (ok : projectOriginalMixedHead s q w tape = some out) (nonunary : tape.length ≠ 1)
    {n : Nat} {pos : Positions n} {rel : List (Fin n × Fin n)} {first : GeneralDeclarativeI65.I72.Producer479.Site s pos}
    (rootQuery : first.query = out)
    {palette : SignedPalette486 n} {arg : Nat} {permit : CandidateVisitKey485 n → Bool}
    {Allowed : CandidateVisitKey485 n → Prop}
    (lawful : ∀ k, permit k = true ↔ Allowed k)
    {keys wires} (ran : compileScopedFootprint487 rel palette arg first permit = some (keys,wires)) :
    keys = [] := by
  cases keys with
  | nil => rfl
  | cons key rest =>
    have hit : key ∈ key::rest := List.mem_cons_self ..
    obtain ⟨visit,path,proper,_,_⟩ :=
      (successful_scoped_footprint_covers_exactly_independent_prefix_authorized_old_visits487
        ran Allowed lawful key).mp hit
    exact False.elim (proper
      (a_successful_nonunary_projection_still_has_no_proper_old_geometric_trail536
        ok nonunary rootQuery path))

end Yulang.G21OriginalKind535
