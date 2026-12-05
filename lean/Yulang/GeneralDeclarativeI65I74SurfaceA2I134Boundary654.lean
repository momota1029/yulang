import Yulang.GeneralDeclarativeI65I74SurfaceA2I134NominalDict654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

theorem ordered_static_result_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) :
    runScopedWhere files q = some (.staticRejected p) ↔
      OriginalOrderedStaticWritten files q p ∧ p.faults ≠ [] := by
  constructor
  · intro call
    have both : runCombined files q = some ⟨.staticRejected p,none⟩ := by
      simp [runCombined,call]
    exact ⟨((combined_boundary_exact _ _ _).mp both).1,
      ((combined_boundary_exact _ _ _).mp both).2.1⟩
  · rintro ⟨written,notEmpty⟩
    simp [runScopedWhere,(original_ordered_static_exact _ _ _).mpr written,notEmpty]

def OptionalReadyDictionaryWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Option ReadyWhereDict654 → Prop
  | some d => ReadyDictionaryWritten files q p d
  | none => ∀ d, ¬ ReadyDictionaryWritten files q p d

theorem optional_ready_dictionary_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (d : Option ReadyWhereDict654) :
    readReadyDictionary files q p = d ↔ OptionalReadyDictionaryWritten files q p d := by
  cases d with
  | some w => exact ready_dictionary_exact _ _ _ _
  | none =>
    constructor
    · intro none w ready
      have read := (ready_dictionary_exact _ _ _ _).mpr ready
      rw [none] at read
      contradiction
    · intro none
      cases read : readReadyDictionary files q p with
      | none => rfl
      | some w => exact False.elim (none w ((ready_dictionary_exact _ _ _ _).mp read))

structure OriginalResult654 where
  judgment : ScopeResult654
  ready : Option ReadyWhereDict654
  deriving DecidableEq, Repr

def runOriginalResult (files : List OriginalFile) (q : OriginalOccurrence) : Option OriginalResult654 := do
  let r ← runScopedWhere files q
  match r with
  | .staticRejected _ => return ⟨r,none⟩
  | .elected p => return ⟨r,readReadyDictionary files q p⟩

def OriginalResultWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalResult654) : Prop :=
  match r.judgment with
  | .staticRejected p => OriginalOrderedStaticWritten files q p ∧ p.faults ≠ [] ∧ r.ready = none
  | .elected p => TypedElectionWritten files q p ∧ OptionalReadyDictionaryWritten files q p r.ready

/-- Exact observer at this original scope, including ordered static
diagnostics, all four selection outcomes and optional closed dictionary.
This theorem does not declare language-wide dictionary failure or freeze
the wider I-134 proposition. -/
theorem original_result_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalResult654) :
    runOriginalResult files q = some r ↔ OriginalResultWritten files q r := by
  constructor
  · intro h
    unfold runOriginalResult at h
    obtain ⟨s,read,run⟩ := Option.bind_eq_some_iff.mp h
    cases s with
    | staticRejected x =>
      cases Option.some.inj run
      obtain ⟨independent,no⟩ := (ordered_static_result_exact _ _ _).mp read
      exact ⟨independent,no,rfl⟩
    | elected p =>
      cases Option.some.inj run
      exact ⟨(typed_election_exact _ _ _).mp read,(optional_ready_dictionary_exact _ _ _ _).mp rfl⟩
  · intro h
    cases r with
    | mk judgment dict =>
      cases judgment with
      | staticRejected x =>
        obtain ⟨written,bad,rfl⟩ := h
        simp [runOriginalResult,(ordered_static_result_exact _ _ _).mpr ⟨written,bad⟩]
      | elected p =>
        obtain ⟨written,d⟩ := h
        simp [runOriginalResult,(typed_election_exact _ _ _).mpr written,
          (optional_ready_dictionary_exact _ _ _ _).mpr d]

def checkOriginalResult (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalResult654) : Bool :=
  decide (runOriginalResult files q = some r)

theorem check_original_result_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalResult654) :
    checkOriginalResult files q r = true ↔ OriginalResultWritten files q r := by
  simp only [checkOriginalResult,decide_eq_true_eq,original_result_exact]

theorem checked_nominal_original_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : NominalDict654)
    (accepted : checkOriginalResult files q ⟨.elected p,some (.nominal w)⟩ = true) :
    ∀ (v : Fin 4 → RegularVal635) (rows : GlobalRows),
      (LeftValueMeaning v ∧ SourceRosterRows p.inputs.source rows) ↔
        ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) v ∧
          rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
          GlobalModel w.rowEdges rows) :=
  nominal_where_models _ _ _ _ ((check_original_result_exact _ _ _).mp accepted).2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
