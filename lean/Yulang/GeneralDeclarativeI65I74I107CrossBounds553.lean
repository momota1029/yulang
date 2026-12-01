import Yulang.GeneralDeclarativeI65I74I107SharedActualWitness552
import Yulang.CommonNominalFullConstructors

set_option maxHeartbeats 900000

namespace Yulang.I107FixedGoals550
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullCarrier (Subtype)

abbrev OrdinaryWindow553 := TyTerm Nat × TyTerm Nat

def lowerUnion553 : List OrdinaryWindow553 → TyTerm Nat
  | [] => .bottom
  | w :: rest => .union w.1 (lowerUnion553 rest)

def AllCrossBounds553 (m : Assignment550) (ws : List OrdinaryWindow553) : Prop :=
  ∀ a ∈ ws, ∀ b ∈ ws,
    Subtype (OrdinaryTyAt552 m a.1) (OrdinaryTyAt552 m b.2)

def OneTypeForWindows553 (m : Assignment550) (ws : List OrdinaryWindow553) (t : TyTerm Nat) : Prop :=
  ∀ w ∈ ws, OccupiesOrdinarySpan552 m w.1 w.2 t

theorem the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553
    (m : Assignment550) (ws : List OrdinaryWindow553) (u : TyTerm Nat) :
    Subtype (OrdinaryTyAt552 m (lowerUnion553 ws)) (OrdinaryTyAt552 m u) ↔
      ∀ w ∈ ws, Subtype (OrdinaryTyAt552 m w.1) (OrdinaryTyAt552 m u) := by
  induction ws with
  | nil =>
    exact ⟨fun _ w mem => False.elim (List.not_mem_nil mem),
      fun _ => full_carrier_bottom_is_below_any_endpoint_value552 _⟩
  | cons w rest ih =>
    change Subtype (.union (OrdinaryTyAt552 m w.1) (OrdinaryTyAt552 m (lowerUnion553 rest)))
        (OrdinaryTyAt552 m u) ↔ _
    rw [CommonNominalFullCarrier.common_union_is_join, ih]
    constructor
    · rintro ⟨first,later⟩ v mem
      rcases List.mem_cons.mp mem with rfl|other
      · exact first
      · exact later v other
    · intro upper
      exact ⟨upper w (List.mem_cons_self ..),fun v p => upper v (List.mem_cons_of_mem _ p)⟩

theorem every_written_lower_bound_is_below_the_constructed_lower_union553
    (m : Assignment550) (ws : List OrdinaryWindow553) (a : OrdinaryWindow553) (mem : a ∈ ws) :
    Subtype (OrdinaryTyAt552 m a.1) (OrdinaryTyAt552 m (lowerUnion553 ws)) :=
  (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m ws (lowerUnion553 ws)).mp
    (CommonNominalFullCarrier.subtype_refl _) a mem

theorem one_common_type_implies_all_cross_bounds_including_the_diagonal553
    {m : Assignment550} {ws : List OrdinaryWindow553} {w : TyTerm Nat}
    (actual : OneTypeForWindows553 m ws w) : AllCrossBounds553 m ws :=
  fun a ha b hb => CommonNominalFullCarrier.subtype_trans (actual a ha).1 (actual b hb).2

theorem all_cross_bounds_make_the_lower_union_a_common_actual_type553
    {m : Assignment550} {ws : List OrdinaryWindow553} (cross : AllCrossBounds553 m ws) :
    OneTypeForWindows553 m ws (lowerUnion553 ws) := by
  intro w hw
  exact ⟨every_written_lower_bound_is_below_the_constructed_lower_union553 m ws w hw,
    (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m ws w.2).mpr
      (fun a ha => cross a ha w hw)⟩

theorem finite_windows_have_a_common_type_exactly_when_all_cross_bounds_hold553
    (m : Assignment550) (ws : List OrdinaryWindow553) :
    (∃ w, OneTypeForWindows553 m ws w) ↔ AllCrossBounds553 m ws :=
  ⟨fun h => by obtain ⟨_,w⟩ := h; exact one_common_type_implies_all_cross_bounds_including_the_diagonal553 w,
    fun h => ⟨lowerUnion553 ws,all_cross_bounds_make_the_lower_union_a_common_actual_type553 h⟩⟩

theorem the_canonical_common_type_is_below_every_other_common_type553
    {m : Assignment550} {ws : List OrdinaryWindow553} {w : TyTerm Nat}
    (has : OneTypeForWindows553 m ws w) :
    Subtype (OrdinaryTyAt552 m (lowerUnion553 ws)) (OrdinaryTyAt552 m w) :=
  (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m ws w).mpr (fun a ha => (has a ha).1)

theorem the_same_written_union_works_in_each_assignment_where_the_fixed_family_has_a_common_type553
    (admittedAssignments : Assignment550 → Prop) (ws : List OrdinaryWindow553) :
    (∀ m, admittedAssignments m → ∃ w, OneTypeForWindows553 m ws w) ↔
      ∀ m, admittedAssignments m → OneTypeForWindows553 m ws (lowerUnion553 ws) := by
  constructor
  · intro existsAt m valid
    obtain ⟨w,good⟩ := existsAt m valid
    exact all_cross_bounds_make_the_lower_union_a_common_actual_type553
      (one_common_type_implies_all_cross_bounds_including_the_diagonal553 good)
  · intro common m valid
    exact ⟨lowerUnion553 ws,common m valid⟩

end Yulang.I107FixedGoals550

namespace Yulang.I107FixedGoals550
open Core.PresenceGeneration (TyTerm)
open CommonDeclaredNominalInspection (Registry)
open CommonNominalFullCarrier (Subtype)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives context_derives_ordinary_exact)

def unaryOrdinaryWindow553 (key : Nat) (w : OrdinaryWindow553) :=
  oneInvariantWindow552 key (.ordinary w.1) (.ordinary w.2)

private theorem from_invariant_comparison_read_all_four_bounds553
    {reg : Registry} {m : Assignment550} {name : Nat} {a b : OrdinaryWindow553}
    (declared : reg[name]? = some [invariantValueParameter552])
    (cmp : ContextDerives reg m false (unaryOrdinaryWindow553 name a) (unaryOrdinaryWindow553 name b)) :
    Subtype (OrdinaryTyAt552 m a.1) (OrdinaryTyAt552 m a.2) ∧
    Subtype (OrdinaryTyAt552 m b.1) (OrdinaryTyAt552 m b.2) ∧
    Subtype (OrdinaryTyAt552 m a.1) (OrdinaryTyAt552 m b.2) ∧
    Subtype (OrdinaryTyAt552 m b.1) (OrdinaryTyAt552 m a.2) := by
  cases cmp with
  | nominal regAt arguments =>
    cases Option.some.inj (regAt.symm.trans declared)
    cases arguments with
    | cons arg _ =>
      cases arg with
      | invariantValue aa bb ab ba =>
        exact ⟨(context_derives_ordinary_exact _ _ _ _ _).mp aa,
          (context_derives_ordinary_exact _ _ _ _ _).mp bb,
          (context_derives_ordinary_exact _ _ _ _ _).mp ab,
          (context_derives_ordinary_exact _ _ _ _ _).mp ba⟩

theorem on_ordinary_windows_one_invariant_comparison_has_one_actual_join_witness553
    {reg : Registry} {m : Assignment550} {key : Nat} {a b : OrdinaryWindow553}
    (declared : reg[key]? = some [invariantValueParameter552]) :
    ContextDerives reg m false (unaryOrdinaryWindow553 key a) (unaryOrdinaryWindow553 key b) ↔
      ∃ w, OccupiesOrdinarySpan552 m a.1 a.2 w ∧ OccupiesOrdinarySpan552 m b.1 b.2 w := by
  constructor
  · intro cmp
    obtain ⟨aa,bb,ab,ba⟩ := from_invariant_comparison_read_all_four_bounds553 declared cmp
    have all : AllCrossBounds553 m [a,b] := by
      intro x xmem y ymem
      have x' : x = a ∨ x = b := by simpa using xmem
      have y' : y = a ∨ y = b := by simpa using ymem
      rcases x' with rfl|rfl <;> rcases y' with rfl|rfl <;> assumption
    have witness := all_cross_bounds_make_the_lower_union_a_common_actual_type553 all
    exact ⟨lowerUnion553 [a,b],witness a (by simp),witness b (by simp)⟩
  · rintro ⟨_,aw,bw⟩
    exact (one_shared_actual_value_implies_both_invariant_window_comparisons552 declared aw bw).1

theorem the_whole_finite_family_has_one_type_iff_every_pair_of_invariant_windows_compares553
    {reg : Registry} {m : Assignment550} {key : Nat} (ws : List OrdinaryWindow553)
    (declared : reg[key]? = some [invariantValueParameter552]) :
    (∃ w, OneTypeForWindows553 m ws w) ↔
      ∀ a ∈ ws, ∀ b ∈ ws,
        DeclaredSame reg m (unaryOrdinaryWindow553 key a) (unaryOrdinaryWindow553 key b) := by
  constructor
  · rintro ⟨_,witness⟩ a ha b hb
    exact one_shared_actual_value_implies_both_invariant_window_comparisons552 declared (witness a ha) (witness b hb)
  · intro compares
    apply (finite_windows_have_a_common_type_exactly_when_all_cross_bounds_hold553 m ws).mpr
    intro a ha b hb
    exact (from_invariant_comparison_read_all_four_bounds553 declared (compares a ha b hb).1).2.2.1

def bottomClosedWindow553 : OrdinaryWindow553 := (.bottom,.bottom)
def fullWindow553 : OrdinaryWindow553 := (.bottom,.top)
def topClosedWindow553 : OrdinaryWindow553 := (.top,.top)

theorem the_two_verified_adjacent_invariant_steps_do_not_supply_a_witness_for_all_three553
    (m : Assignment550) :
    DeclaredSame extremeInvariantTable552 m (unaryOrdinaryWindow553 0 bottomClosedWindow553)
      (unaryOrdinaryWindow553 0 fullWindow553) ∧
    DeclaredSame extremeInvariantTable552 m (unaryOrdinaryWindow553 0 fullWindow553)
      (unaryOrdinaryWindow553 0 topClosedWindow553) ∧
    ¬ ∃ w, OneTypeForWindows553 m [bottomClosedWindow553,fullWindow553,topClosedWindow553] w := by
  have localSteps := invariant_same_is_not_transitive_on_real_endpoint_descriptions552 m
  refine ⟨localSteps.1,localSteps.2.1,?_⟩
  intro h
  have pair := (the_whole_finite_family_has_one_type_iff_every_pair_of_invariant_windows_compares553
    (reg := extremeInvariantTable552) (m := m) (key := 0)
    [bottomClosedWindow553,fullWindow553,topClosedWindow553] rfl).mp h
  exact localSteps.2.2 (pair bottomClosedWindow553 (by simp) topClosedWindow553 (by simp))

end Yulang.I107FixedGoals550

namespace Yulang.I107FixedGoals550
open CommonNominalFullCarrier (Subtype Equivalent)
open Core.PresenceGeneration (TyTerm)

def DirectionalBlockBound553 (m : Assignment550) (before after : List OrdinaryWindow553) : Prop :=
  ∀ w ∈ after, Subtype (OrdinaryTyAt552 m (lowerUnion553 before)) (OrdinaryTyAt552 m w.2)

theorem merging_two_blocks_needs_both_directions_and_each_internal_check553
    (m : Assignment550) (before after : List OrdinaryWindow553) :
    AllCrossBounds553 m (before ++ after) ↔
      AllCrossBounds553 m before ∧ AllCrossBounds553 m after ∧
      DirectionalBlockBound553 m before after ∧ DirectionalBlockBound553 m after before := by
  constructor
  · intro merged
    refine ⟨fun a ha b hb => merged a (List.mem_append_left _ ha) b (List.mem_append_left _ hb),
      fun a ha b hb => merged a (List.mem_append_right _ ha) b (List.mem_append_right _ hb), ?_, ?_⟩
    · intro b hb
      apply (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m before b.2).mpr
      exact fun a ha => merged a (List.mem_append_left _ ha) b (List.mem_append_right _ hb)
    · intro b hb
      apply (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m after b.2).mpr
      exact fun a ha => merged a (List.mem_append_right _ ha) b (List.mem_append_left _ hb)
  · rintro ⟨left,right,forward,backward⟩ a ha b hb
    rcases List.mem_append.mp ha with leftA|rightA <;> rcases List.mem_append.mp hb with leftB|rightB
    · exact left a leftA b leftB
    · exact (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m before b.2).mp
        (forward b rightB) a leftA
    · exact (the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m after b.2).mp
        (backward b leftB) a rightA
    · exact right a rightA b rightB

theorem the_join_for_a_joined_block_is_equivalent_to_joining_the_two_chosen_terms553
    (m : Assignment550) (a b : List OrdinaryWindow553) :
    Equivalent (OrdinaryTyAt552 m (lowerUnion553 (a++b)))
      (OrdinaryTyAt552 m (.union (lowerUnion553 a) (lowerUnion553 b))) := by
  have upper (u : TyTerm Nat) :
      Subtype (OrdinaryTyAt552 m (lowerUnion553 (a++b))) (OrdinaryTyAt552 m u) ↔
      Subtype (OrdinaryTyAt552 m (.union (lowerUnion553 a) (lowerUnion553 b))) (OrdinaryTyAt552 m u) := by
    have join :
        Subtype (OrdinaryTyAt552 m (.union (lowerUnion553 a) (lowerUnion553 b))) (OrdinaryTyAt552 m u) ↔
        Subtype (OrdinaryTyAt552 m (lowerUnion553 a)) (OrdinaryTyAt552 m u) ∧
        Subtype (OrdinaryTyAt552 m (lowerUnion553 b)) (OrdinaryTyAt552 m u) :=
      CommonNominalFullCarrier.common_union_is_join
        (OrdinaryTyAt552 m (lowerUnion553 a)) (OrdinaryTyAt552 m (lowerUnion553 b)) (OrdinaryTyAt552 m u)
    have both := the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m (a++b) u
    have fromA := the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m a u
    have fromB := the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553 m b u
    constructor
    · intro h
      have every := both.mp h
      exact join.mpr ⟨fromA.mpr (fun x hx => every x (List.mem_append_left _ hx)),
        fromB.mpr (fun x hx => every x (List.mem_append_right _ hx))⟩
    · intro h
      obtain ⟨first,last⟩ := join.mp h
      apply both.mpr
      intro x hx
      exact (List.mem_append.mp hx).elim (fromA.mp first x) (fromB.mp last x)
  exact ⟨(upper _).mpr (CommonNominalFullCarrier.subtype_refl _),
    (upper _).mp (CommonNominalFullCarrier.subtype_refl _)⟩

end Yulang.I107FixedGoals550
