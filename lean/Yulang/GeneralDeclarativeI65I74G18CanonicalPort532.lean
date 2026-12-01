import Yulang.GeneralDeclarativeI65I74G18Offset532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open CommonNominalFullCarrier (Ty Equivalent)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

noncomputable def canonicalOutputIndex532
    {R : SourcePrimitives} (pre : FullState) {root : OriginalCompleted532 R pre.base}
    (out : OriginalCompletedOutput532 root) : Nat :=
  pre.retained.length + (beforeWherePath532 root.seen.source out.path).getD 0 + out.output.val

theorem canonical_index_selects_the_original_typed_output_not_an_equal_duplicate532
    {R : SourcePrimitives} (pre : FullState) {root : OriginalCompleted532 R pre.base}
    (out : OriginalCompletedOutput532 root) :
    (completedPost532 pre root).retained[canonicalOutputIndex532 pre out]? = some out.row := by
  obtain ⟨start,exactStart,retained⟩ :=
    original_where_path_has_a_canonical_literal_postwrite_index532 pre out
  simpa [canonicalOutputIndex532,exactStart] using retained

noncomputable def canonicalRetention532
    {R : SourcePrimitives} (pre : FullState) {root : OriginalCompleted532 R pre.base}
    (out : OriginalCompletedOutput532 root) : PositionalRetention532 pre out :=
  ⟨canonicalOutputIndex532 pre out,Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),
    canonical_index_selects_the_original_typed_output_not_an_equal_duplicate532 pre out⟩

/-- Choose the physical row position from the source path and output
ordinal, never from the location proposed by the report or a search
among equal values or even identical typed write copies. -/
noncomputable def canonicalOriginalPort532
    {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (p : OriginalPort532 pre q out) : OriginalPort532 pre q out :=
  {p with pin := canonicalRetention532 pre out}

theorem every_root_offset_is_zero532
    {pre : FullState} {q : Request} {w : CompletedEntry438.Wire438}
    (a : CompletedEntry438.Replay438 pre.base q w) :
    canonicalOutputIndex532 (liftState pre.base) (completedRootOutput532 (c438Original532 a)) =
      (c438Port532 a).pin.position := by
  rfl

/-- Covers only the independently supplied actual source and current
authorized port. It preserves old physical rows and returns no checker
witness, no candidate election, and no new grants. -/
def G18Goal532 : Prop :=
  SourceSupport502.SourceSupply522 →
  ∀ (R : SourcePrimitives) (pre : FullState) (q : Request)
    (root : OriginalCompleted532 R pre.base) (out : OriginalCompletedOutput532 root)
    (port : OriginalPort532 pre q out) (rev : Nat) (allowed : Prop)
    (catalogue : ExactPortCatalogue532 (canonicalOriginalPort532 port) rev allowed),
  readCompletedOutput532 root out.path out.output.val = some out ∧
  (completedPost532 pre root).retained[canonicalOutputIndex532 pre out]? = some out.row ∧
  ∀ offered,
    (readOriginalPort532 (canonicalOriginalPort532 port) rev catalogue.entries offered = .rawRootK2
      ↔ RootCycle pre.base q) ∧
    (readOriginalPort532 (canonicalOriginalPort532 port) rev catalogue.entries offered = .reopened
      ↔ ¬ RootCycle pre.base q ∧
        offered = (canonicalOriginalPort532 port).record rev ∧ allowed) ∧
    (readOriginalPort532 (canonicalOriginalPort532 port) rev catalogue.entries offered = .reopened →
      ∀ m, FitsFull (completedPost532 pre root) m →
        ∃ v : Ty, out.row.output.receipt.actualEquation m =
          some (q.demand.arguments[port.input].lower,v) ∧
          Equivalent (m.assignment q.demand.arguments[port.input].lower).1 v)

theorem local_G18_scope_with_canonical_original_write_and_existing_current_port532 : G18Goal532 := by
  intro _ R pre q root out port rev allowed catalogue
  let exactPort := canonicalOriginalPort532 port
  refine ⟨original_completed_path_and_output_are_complete_for_the_reader532 out,
    canonical_index_selects_the_original_typed_output_not_an_equal_duplicate532 pre out,?_⟩
  intro offered
  refine ⟨original_port_K2_uses_the_ordinary_raw_state_even_with_release532 exactPort rev _ _,
    original_port_reopening_reflects_current_supplied_authority532 exactPort rev catalogue offered,?_⟩
  intro _ m fit
  obtain ⟨v,_,_,read,equal⟩ := exact_released_B6_output_means_the_original_receiver_in_post_models532
    exactPort m fit
  exact ⟨v,read,equal⟩

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
