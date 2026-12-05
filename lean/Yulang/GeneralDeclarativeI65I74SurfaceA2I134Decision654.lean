import Yulang.GeneralDeclarativeI65I74SurfaceA2I134WhereInput654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

theorem clean_static_replay (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) (written : StaticAnswerWritten files q p) (empty : p.faults = []) :
    readOriginalStatic files q = some p := by
  obtain ⟨ds,run,attested⟩ := original_static_complete _ _ _ written.1 written.2.1
  have faultOnly : ∀ m ∈ ds, False := by
    intro m mem
    have fault : MethodFaultWritten p.methods m := (attested.2.2.1 m).mp mem
    have no := (written.2.2.1 m).mpr fault
    rw [empty] at no
    exact List.not_mem_nil no
  have dsEmpty : ds = [] := by
    cases ds with
    | nil => rfl
    | cons x xs => exact False.elim (faultOnly x List.mem_cons_self)
  have same : {p with faults := ds} = p := by rw [dsEmpty,← empty]
  simpa only [same] using run

/-- Exactly both directions for a clean typed election: no decoder result,
producer witness or scope roster is a caller input. The judgement is an
election (and old release), not synthesis of all associated outputs. -/
theorem typed_election_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) :
    runScopedWhere files q = some (.elected p) ↔ TypedElectionWritten files q p := by
  constructor
  · exact scoped_where_sound files q (.elected p)
  · rintro ⟨st,empty,inp,pre,agree,h⟩
    have s := clean_static_replay files q p.statics st empty
    have i := (original_where_input_exact _ _ _ _).mpr inp
    have r := (original_prelude_exact _ _ _).mpr pre
    have e := (where_election_exact _ _ _).mpr h
    cases p
    simp [runScopedWhere,s,i,r,e,agree]
    exact empty

/-- A statically bad loaded bundle can always generate a nonempty
attested diagnostic, without any well-typed release/argument assumption.
The generated order is canonical on the executable side. -/
theorem typed_static_diagnostic_complete (files : List OriginalFile) (q : OriginalOccurrence)
    (seed : OriginalStatic654) (source : StaticInputsWritten files q seed)
    (known : RolesBound seed.methods) (bad : ∃ d, MethodFaultWritten seed.methods d) :
    ∃ ds, runScopedWhere files q = some (.staticRejected {seed with faults := ds}) ∧
      StaticAnswerWritten files q {seed with faults := ds} ∧ ds ≠ [] := by
  obtain ⟨ds,run,attested⟩ := original_static_complete _ _ _ source known
  obtain ⟨d,bad⟩ := bad
  have mem : d ∈ ds := (attested.2.2.1 d).mpr bad
  have nonempty : ds ≠ [] := fun h => (List.not_mem_nil (h ▸ mem))
  refine ⟨ds,?_,attested,nonempty⟩
  simp [runScopedWhere,run,nonempty]

def checkScopedWhere (files : List OriginalFile) (q : OriginalOccurrence)
    (guess : ScopeResult654) : Bool :=
  decide (runScopedWhere files q = some guess)

theorem check_typed_election_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) :
    checkScopedWhere files q (.elected p) = true ↔ TypedElectionWritten files q p := by
  simp only [checkScopedWhere,decide_eq_true_eq,typed_election_exact]

theorem check_original_static_rejection_sound (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) (ok : checkScopedWhere files q (.staticRejected p) = true) :
    StaticAnswerWritten files q p ∧ p.faults ≠ [] :=
  scoped_where_sound _ _ _ (of_decide_eq_true ok)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
