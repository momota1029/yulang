import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Literal654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure GroundDict654 where
  selected : WhereCandidate654
  member : LiteralMember654
  clauses : List GroundWhereLeaf654
  row : Receipt
  actualPort : FileSite
  demandPort : FileSite
  valueEdges : List (SourceEquality 4)
  rowEdges : List (RowKey × RowKey)
  deriving DecidableEq, Repr

def visibleForHead (p : WhereInput654) (h : HeadRead) : List WhereCandidate654 :=
  p.rows.filter (fun c => c.head.head.visibility.visible && c.head == h)

/-- A dictionary is produced after, never in order to recognize, the
keeper. This particular dictionary supports original closed unary
named-output where clauses and ordinary string members. Returning none
is not a language-wide error judgement. -/
def readGroundDictionary (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Option GroundDict654 := do
  let .kept h := p.decision | none
  let w ← unique (visibleForHead p.inputs h)
  let e ← readEntry files q.path
  let a := p.inputs.source.argument
  let member ← selectLiteralMember files e w a.call.method
  let children ← w.clauses.mapM (readGroundWhereLeaf files p.prelude)
  let lo ← certifySlice files (receiverWindow a) a.call.receiver.emit
  let hi ← certifySlice files (headFirstWindow w.head) w.head.head.first.emit
  return ⟨w,member,children,makeReceipt a w.head,lo,hi,valueSliceEdges lo,rosterFlows p.inputs.source⟩

def GroundDictWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654) : Prop :=
  ∃ h e, p.decision = .kept h ∧ visibleForHead p.inputs h = [w.selected] ∧
    EntryReadWritten files q.path e ∧
    LiteralSelectionWritten files e w.selected p.inputs.source.argument.call.method w.member ∧
    Corresponds (GroundWhereLeafWritten files p.prelude) w.selected.clauses w.clauses ∧
    w.row = makeReceipt p.inputs.source.argument w.selected.head ∧
    w.actualPort = receiverWindow p.inputs.source.argument ∧
    WindowInOriginal files p.inputs.source.argument.call.receiver.emit.toUTF8 w.actualPort ∧
    w.demandPort = headFirstWindow w.selected.head ∧
    WindowInOriginal files w.selected.head.head.first.emit.toUTF8 w.demandPort ∧
    w.valueEdges = valueSliceEdges w.actualPort ∧ w.rowEdges = rosterFlows p.inputs.source

theorem ground_dictionary_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654) :
    readGroundDictionary files q p = some w ↔ GroundDictWritten files q p w := by
  have leaves := map_read_exact (readGroundWhereLeaf files p.prelude)
    (GroundWhereLeafWritten files p.prelude) (fun a b => ground_where_leaf_exact files p.prelude a b)
  constructor
  · intro read
    unfold readGroundDictionary at read
    split at read
    next h decision =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
      obtain ⟨cand,uniqueCand,e,entry,member,body,children,readLeaves,l,readL,r,readR,doneq⟩ := read
      cases Option.some.inj doneq
      obtain ⟨left,lb⟩ := (certify_original_exact _ _ _ _).mp readL
      obtain ⟨right,rb⟩ := (certify_original_exact _ _ _ _).mp readR
      exact ⟨h,e,decision,(unique_exact _ _).mp uniqueCand,(direct_entry_exact _ _ _).mp entry,
        (select_literal_exact _ _ _ _ _).mp body,(leaves _ _).mp readLeaves,
        rfl,left,lb,right,rb,rfl,rfl⟩
    next => contradiction
  · rintro ⟨h,e,pick,single,entry,member,ds,row,actual,lb,demand,rb,vr,rr⟩
    have choose := (unique_exact _ _).mpr single
    have er := (direct_entry_exact _ _ _).mpr entry
    have mr := (select_literal_exact _ _ _ _ _).mpr member
    have cr := (leaves _ _).mpr ds
    have left := (certify_original_exact _ _ _ _).mpr ⟨actual,lb⟩
    have right := (certify_original_exact _ _ _ _).mpr ⟨demand,rb⟩
    cases w
    dsimp only at *
    simp [readGroundDictionary,pick,choose,er,mr,cr,left,right,row,vr,rr]

structure Combined654 where
  report : ScopeResult654
  dictionary : Option GroundDict654
  deriving DecidableEq, Repr

def runCombined (files : List OriginalFile) (q : OriginalOccurrence) : Option Combined654 := do
  let r ← runScopedWhere files q
  match r with
  | .staticRejected _ => return ⟨r,none⟩
  | .elected p => return ⟨r,readGroundDictionary files q p⟩

def DictResultWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Option GroundDict654 → Prop
  | some w => GroundDictWritten files q p w
  | none => ∀ w, ¬ GroundDictWritten files q p w

theorem dictionary_result_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : Option GroundDict654) :
    readGroundDictionary files q p = w ↔ DictResultWritten files q p w := by
  cases w with
  | some w => exact ground_dictionary_exact _ _ _ _
  | none =>
    constructor
    · intro no w written
      have e := (ground_dictionary_exact _ _ _ _).mpr written
      rw [no] at e
      contradiction
    · intro no
      cases r : readGroundDictionary files q p with
      | none => rfl
      | some w => exact False.elim (no w ((ground_dictionary_exact _ _ _ _).mp r))

/-- For clean reports, the independently written selection and the
presence or absence of a bounded dictionary both have exact converses. -/
theorem combined_elected_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : Option GroundDict654) :
    runCombined files q = some ⟨.elected p,w⟩ ↔
    TypedElectionWritten files q p ∧ DictResultWritten files q p w := by
  constructor
  · intro h
    unfold runCombined at h
    obtain ⟨out,run,eo⟩ := Option.bind_eq_some_iff.mp h
    cases out with
    | staticRejected r =>
      have impossible : ScopeResult654.staticRejected r = .elected p :=
        congrArg Combined654.report (Option.some.inj eo)
      cases impossible
    | elected r =>
      have pair := Combined654.mk.inj (Option.some.inj eo)
      cases ScopeResult654.elected.inj pair.1
      exact ⟨(typed_election_exact _ _ _).mp run,(dictionary_result_exact _ _ _ _).mp pair.2⟩
  · rintro ⟨typed,dict⟩
    simp [runCombined,(typed_election_exact _ _ _).mpr typed,
      (dictionary_result_exact _ _ _ _).mpr dict]

theorem combined_diagnostic_never_materializes (files : List OriginalFile) (q : OriginalOccurrence)
    (p : OriginalStatic654) (w : Option GroundDict654)
    (run : runCombined files q = some ⟨.staticRejected p,w⟩) :
    w = none ∧ StaticAnswerWritten files q p ∧ p.faults ≠ [] := by
  unfold runCombined at run
  obtain ⟨out,source,doneq⟩ := Option.bind_eq_some_iff.mp run
  cases out with
  | elected r =>
    have impossible : ScopeResult654.elected r = .staticRejected p :=
      congrArg Combined654.report (Option.some.inj doneq)
    cases impossible
  | staticRejected r =>
    have pair := Combined654.mk.inj (Option.some.inj doneq)
    cases ScopeResult654.staticRejected.inj pair.1
    exact ⟨pair.2.symm,scoped_where_sound _ _ _ source⟩

theorem ground_dictionary_all_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654) (auth : GroundDictWritten files q p w)
    (v : Fin 4 → RegularVal635) (rows : GlobalRows) :
    (LeftValueMeaning v ∧ SourceRosterRows p.inputs.source rows) ↔
      ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) v ∧
        rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
        GlobalModel w.rowEdges rows) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,vr,rr⟩ := auth
  rw [vr,rr,← left_value_graph_exact,← roster_model_exact]

def checkCombined (files : List OriginalFile) (q : OriginalOccurrence) (w : Combined654) : Bool :=
  decide (runCombined files q = some w)

theorem check_combined_clean_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : Option GroundDict654) :
    checkCombined files q ⟨.elected p,w⟩ = true ↔
      TypedElectionWritten files q p ∧ DictResultWritten files q p w := by
  simp only [checkCombined,decide_eq_true_eq,combined_elected_exact]

theorem checked_original_dictionary_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654)
    (accepted : checkCombined files q ⟨.elected p,some w⟩ = true) :
    ∀ (v : Fin 4 → RegularVal635) (rows : GlobalRows),
      (LeftValueMeaning v ∧ SourceRosterRows p.inputs.source rows) ↔
        ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) v ∧
          rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
          GlobalModel w.rowEdges rows) :=
  ground_dictionary_all_models files q p w
    ((check_combined_clean_exact _ _ _ _).mp accepted).2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
