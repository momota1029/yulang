import Yulang.GeneralDeclarativeI65I74G06LiteralOwnerTransition501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported)
open GeneralDeclarativeWitnessOrigins350 (Table)

theorem g06_finite_list_of_ever_present_items_has_a_common_stage501
    {α : Type} (items : List α) (present : Nat → α → Prop)
    (grows : ∀ i j, i ≤ j → ∀ x, present i x → present j x)
    (each : ∀ x ∈ items, ∃ i, present i x) :
    ∃ i, ∀ j, i ≤ j → ∀ x ∈ items, present j x := by
  induction items with
  | nil => exact ⟨0,by simp⟩
  | cons x rest ih =>
    obtain ⟨i,hx⟩ := each x List.mem_cons_self
    obtain ⟨k,tail⟩ := ih fun y h => each y (List.mem_cons_of_mem _ h)
    refine ⟨max i k,?_⟩
    intro j after y mem
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact grows i j (Nat.le_trans (Nat.le_max_left _ _) after) _ hx
    · exact tail j (Nat.le_trans (Nat.le_max_right _ _) after) y inTail

theorem g06_all_finitely_many_owner_completions_hold_together_at_some_stage501
    (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (owners : List Nat) (each : ∀ owner ∈ owners, ∃ n, done n owner) :
    ∃ n, ∀ j, n ≤ j → ∀ owner ∈ owners, done j owner :=
  g06_finite_list_of_ever_present_items_has_a_common_stage501 owners done grows each

theorem g06_readiness_at_completion_union_iff_same_packet_is_eventually_always_ready501
    {p : FullProblem} (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (s : ∀ n, Supported p.old.state.core.current.ordinary (done n))
    (union : Supported p.old.state.core.current.ordinary (fun owner => ∃ n, done n owner))
    (same : ∀ n row origin, (s n).derivesFrom row origin ↔ union.derivesFrom row origin)
    (t : Nat → Table) (limitTable : Table)
    (exactAt : ∀ n, G06SupportExact498 (s n) (t n)) (exactLimit : G06SupportExact498 union limitTable)
    (frame : G06ReadFrame498 p) (conflict : Nat → G06ReadConflict498) (limitConflict : G06ReadConflict498)
    (key : G06SiteKey498) (w : G06FiniteWitness498) :
    checkG06ConcreteEnvelope499 p limitTable frame limitConflict (.inr (.ready key)) (.inr w) = true ↔
    ∃ n, ∀ j, n ≤ j →
      checkG06ConcreteEnvelope499 p (t j) frame (conflict j) (.inr (.ready key)) (.inr w) = true := by
  have derived (n : Nat) : (s n).derivesFrom = union.derivesFrom := by
    funext row origin
    exact propext (same n row origin)
  constructor
  · intro ready
    obtain ⟨a,stem,_⟩ := (g06_literal_packet_acceptance_factors_through_one_decoded_stem501 exactLimit
      frame limitConflict true key w).mp ready
    obtain ⟨tag,owners,route,complete⟩ :=
      (g06_same_literal_packet_is_ready_iff_some_finite_owner_route_is_complete501 exactLimit (conflict := limitConflict) stem).mp ready
    obtain ⟨n,all⟩ := g06_all_finitely_many_owner_completions_hold_together_at_some_stage501
      done grows owners complete
    refine ⟨n,fun j above => ?_⟩
    exact (g06_same_literal_packet_is_ready_iff_some_finite_owner_route_is_complete501
      (exactAt j) (conflict := conflict j) stem).mpr ⟨tag,owners,(derived j).symm ▸ route,all j above⟩
  · rintro ⟨n,still⟩
    have rows := g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
      (s n) union (same n) (fun _ yes => ⟨n,yes⟩)
    exact (g06_literal_ready_persists_and_literal_delay_reflects_under_backed_row_growth501
      (exactAt n) exactLimit rows frame (conflict n) limitConflict key w).1 (still n (Nat.le_refl _))

theorem g06_delay_at_completion_union_iff_same_decoded_packet_is_delayed_at_every_stage501
    {p : FullProblem} (done : Nat → Nat → Prop)
    (grows : ∀ i j, i ≤ j → ∀ owner, done i owner → done j owner)
    (s : ∀ n, Supported p.old.state.core.current.ordinary (done n))
    (union : Supported p.old.state.core.current.ordinary (fun owner => ∃ n, done n owner))
    (same : ∀ n row origin, (s n).derivesFrom row origin ↔ union.derivesFrom row origin)
    (t : Nat → Table) (limitTable : Table)
    (exactAt : ∀ n, G06SupportExact498 (s n) (t n)) (exactLimit : G06SupportExact498 union limitTable)
    {frame : G06ReadFrame498 p} (conflict : Nat → G06ReadConflict498) (limitConflict : G06ReadConflict498)
    {key : G06SiteKey498} {w : G06FiniteWitness498} {a : G06OriginalSite498 p}
    (stem : G06DecodedAvailabilityStem501 frame key w a) :
    checkG06ConcreteEnvelope499 p limitTable frame limitConflict (.inr (.delayed key)) (.inr w) = true ↔
    ∀ n, checkG06ConcreteEnvelope499 p (t n) frame (conflict n) (.inr (.delayed key)) (.inr w) = true := by
  constructor
  · intro delayed n
    have rows := g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
      (s n) union (same n) (fun _ yes => ⟨n,yes⟩)
    exact (g06_literal_ready_persists_and_literal_delay_reflects_under_backed_row_growth501
      (exactAt n) exactLimit rows frame (conflict n) limitConflict key w).2 delayed
  · intro always
    apply (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      exactLimit limitConflict false stem).mpr
    intro tag known
    have ready := (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      exactLimit limitConflict true stem).mpr ⟨tag,known⟩
    obtain ⟨n,since⟩ := (g06_readiness_at_completion_union_iff_same_packet_is_eventually_always_ready501
      done grows s union same t limitTable exactAt exactLimit frame conflict limitConflict key w).mp ready
    obtain ⟨other,knownThere⟩ := (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      (exactAt n) (conflict n) true stem).mp (since n (Nat.le_refl _))
    exact (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      (exactAt n) (conflict n) false stem).mp (always n) other knownThere

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
