import Yulang.GeneralDeclarativeI65I74G21ExactResolvedBindingSupply549

namespace Yulang.G21OriginalKind535.FixedEffect545

abbrev ResolvedBindingDatabase := List (Nat × ResolvedArrowBinding)

def namedBindings (db : ResolvedBindingDatabase) (n : Nat) : ResolvedBindingDatabase :=
  db.filter (fun e => e.1 == n)

def uniqueResolvedBinding (db : ResolvedBindingDatabase) (n : Nat) : Option ResolvedArrowBinding :=
  match namedBindings db n with
  | [e] => some e.2
  | _ => none

def ResolvedBindingDatabase.AgreesWith (db : ResolvedBindingDatabase) (seed : AuthoredAssignment541) : Prop :=
  ∀ e ∈ db, (seed e.1).1 = e.2.meaning

theorem a_unique_resolved_binding_is_exactly_one_record_for_the_original_binder
    (db : ResolvedBindingDatabase) (n : Nat) (b : ResolvedArrowBinding) :
    uniqueResolvedBinding db n = some b ↔ namedBindings db n = [(n,b)] := by
  unfold uniqueResolvedBinding
  split
  next e h =>
    have mem : e ∈ namedBindings db n := by rw [h]; exact List.Mem.head _
    have name : e.1 = n := by
      unfold namedBindings at mem
      exact beq_iff_eq.mp (List.mem_filter.mp mem).2
    cases e with
    | mk en eb =>
      change en = n at name
      cases name
      simp [h]
  next xs miss =>
    constructor
    · intro h; cases h
    · intro h
      exact False.elim (miss (n,b) h)

theorem unique_finite_binding_lookup_preserves_the_actual_fixed_value
    (db : ResolvedBindingDatabase) {seed : AuthoredAssignment541}
    (agree : db.AgreesWith seed) : ResolvedBindingFrame (uniqueResolvedBinding db) seed := by
  intro n b h
  have raw : (n,b) ∈ namedBindings db n := by
    rw [(a_unique_resolved_binding_is_exactly_one_record_for_the_original_binder db n b).mp h]
    exact List.Mem.head _
  exact agree _ (List.mem_filter.mp raw).1

theorem colliding_binding_records_are_not_silently_selected_by_occurrence_order
    (db : ResolvedBindingDatabase) (n : Nat)
    (duplicate : 2 ≤ (namedBindings db n).length) : uniqueResolvedBinding db n = none := by
  cases h : uniqueResolvedBinding db n with
  | none => rfl
  | some b =>
    rw [(a_unique_resolved_binding_is_exactly_one_record_for_the_original_binder db n b).mp h] at duplicate
    simp at duplicate

theorem records_for_other_binders_do_not_change_any_existing_local_lookup
    (db extra : ResolvedBindingDatabase) (n : Nat)
    (other : ∀ e ∈ extra, e.1 ≠ n) :
    uniqueResolvedBinding (db ++ extra) n = uniqueResolvedBinding db n := by
  have nil : namedBindings extra n = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    exact other e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)
  simp only [uniqueResolvedBinding,namedBindings,List.filter_append]
  change (match namedBindings db n ++ namedBindings extra n with
    | [e] => some e.2 | _ => none) = _
  rw [nil,List.append_nil]
  rfl

end Yulang.G21OriginalKind535.FixedEffect545
