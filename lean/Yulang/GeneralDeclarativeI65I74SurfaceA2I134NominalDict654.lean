import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Nominal654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure NominalDict654 where
  selected : WhereCandidate654
  member : NominalMember654
  clauses : List GroundWhereLeaf654
  row : Receipt
  actualPort : FileSite
  demandPort : FileSite
  valueEdges : List (SourceEquality 4)
  rowEdges : List (RowKey × RowKey)
  deriving DecidableEq, Repr

def readNominalDictionary (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Option NominalDict654 := do
  let .kept h := p.decision | none
  let w ← unique (visibleForHead p.inputs h)
  let e ← readEntry files q.path
  let a := p.inputs.source.argument
  let member ← readNominalMember files e p.prelude w a.call.method
  let children ← w.clauses.mapM (readGroundWhereLeaf files p.prelude)
  let lo ← certifySlice files (receiverWindow a) a.call.receiver.emit
  let hi ← certifySlice files (headFirstWindow w.head) w.head.head.first.emit
  return ⟨w,member,children,makeReceipt a w.head,lo,hi,valueSliceEdges lo,rosterFlows p.inputs.source⟩

def NominalDictWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : NominalDict654) : Prop :=
  ∃ h e, p.decision = .kept h ∧ visibleForHead p.inputs h = [w.selected] ∧
    EntryReadWritten files q.path e ∧
    NominalMemberWritten files e p.prelude w.selected p.inputs.source.argument.call.method w.member ∧
    Corresponds (GroundWhereLeafWritten files p.prelude) w.selected.clauses w.clauses ∧
    w.row = makeReceipt p.inputs.source.argument w.selected.head ∧
    w.actualPort = receiverWindow p.inputs.source.argument ∧
    WindowInOriginal files p.inputs.source.argument.call.receiver.emit.toUTF8 w.actualPort ∧
    w.demandPort = headFirstWindow w.selected.head ∧
    WindowInOriginal files w.selected.head.head.first.emit.toUTF8 w.demandPort ∧
    w.valueEdges = valueSliceEdges w.actualPort ∧ w.rowEdges = rosterFlows p.inputs.source

theorem nominal_dictionary_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : NominalDict654) :
    readNominalDictionary files q p = some w ↔ NominalDictWritten files q p w := by
  have leaves := map_read_exact (readGroundWhereLeaf files p.prelude)
    (GroundWhereLeafWritten files p.prelude) (fun a b => ground_where_leaf_exact files p.prelude a b)
  constructor
  · intro read
    unfold readNominalDictionary at read
    split at read
    next h decision =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
      obtain ⟨cand,uniqueCand,e,entry,member,body,children,readLeaves,l,readL,r,readR,doneq⟩ := read
      cases Option.some.inj doneq
      obtain ⟨left,lb⟩ := (certify_original_exact _ _ _ _).mp readL
      obtain ⟨right,rb⟩ := (certify_original_exact _ _ _ _).mp readR
      exact ⟨h,e,decision,(unique_exact _ _).mp uniqueCand,(direct_entry_exact _ _ _).mp entry,
        (nominal_member_exact _ _ _ _ _ _).mp body,(leaves _ _).mp readLeaves,
        rfl,left,lb,right,rb,rfl,rfl⟩
    next => contradiction
  · rintro ⟨h,e,pick,single,entry,member,ds,row,actual,lb,demand,rb,vr,rr⟩
    have choose := (unique_exact _ _).mpr single
    have er := (direct_entry_exact _ _ _).mpr entry
    have mr := (nominal_member_exact _ _ _ _ _ _).mpr member
    have cr := (leaves _ _).mpr ds
    have left := (certify_original_exact _ _ _ _).mpr ⟨actual,lb⟩
    have right := (certify_original_exact _ _ _ _).mpr ⟨demand,rb⟩
    cases w
    dsimp only at *
    simp [readNominalDictionary,pick,choose,er,mr,cr,left,right,row,vr,rr]

/-- The alternative materializations are mutually exclusive by authored
role declaration, not by whichever solver happened to succeed. -/
theorem literal_nominal_disjoint (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (a : GroundDict654) (b : NominalDict654)
    (left : GroundDictWritten files q p a) (right : NominalDictWritten files q p b) : False := by
  obtain ⟨h,e,keeper,as,ae,⟨rb,r,role,typ,_⟩,_⟩ := left
  obtain ⟨k,f,keep',bs,be,⟨rb',r',_,slot,dflt,role',typ',_⟩,_⟩ := right
  cases OriginalElection.kept.inj (keeper.symm.trans keep')
  have source := (direct_entry_exact _ _ _).mpr ae
  have source' := (direct_entry_exact _ _ _).mpr be
  cases Option.some.inj (source.symm.trans source')
  have heads := List.cons.inj (as.symm.trans bs) |>.1
  have know := List.cons.inj (role.symm.trans (heads.symm ▸ role')) |>.1
  have impossible := (typ.2.2.2.symm.trans ((Prod.mk.inj know).2.symm ▸ typ'.2.2.2))
  cases impossible

inductive ReadyWhereDict654 where
  | string (m : GroundDict654)
  | nominal (m : NominalDict654)
  deriving DecidableEq, Repr

def readReadyDictionary (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Option ReadyWhereDict654 :=
  match readGroundDictionary files q p with
  | some d => some (.string d)
  | none => (readNominalDictionary files q p).map .nominal

def ReadyDictionaryWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (d : ReadyWhereDict654) : Prop :=
  match d with
  | .string w => GroundDictWritten files q p w
  | .nominal w => NominalDictWritten files q p w

theorem ready_dictionary_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (d : ReadyWhereDict654) :
    readReadyDictionary files q p = some d ↔ ReadyDictionaryWritten files q p d := by
  constructor
  · intro rd
    unfold readReadyDictionary at rd
    split at rd
    · rename_i w called
      cases Option.some.inj rd
      exact (ground_dictionary_exact _ _ _ _).mp called
    · obtain ⟨w,called,eq⟩ := Option.map_eq_some_iff.mp rd
      cases eq
      exact (nominal_dictionary_exact _ _ _ _).mp called
  · intro auth
    cases d with
    | string w =>
      simp [readReadyDictionary,(ground_dictionary_exact _ _ _ _).mpr auth]
    | nominal w =>
      have no : readGroundDictionary files q p = none := by
        cases existing : readGroundDictionary files q p with
        | none => rfl
        | some x =>
          exact False.elim
            (literal_nominal_disjoint _ _ _ _ _ ((ground_dictionary_exact _ _ _ _).mp existing) auth)
      simp [readReadyDictionary,no,(nominal_dictionary_exact _ _ _ _).mpr auth]

theorem nominal_where_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : NominalDict654) (auth : NominalDictWritten files q p w)
    (v : Fin 4 → RegularVal635) (rows : GlobalRows) :
    (LeftValueMeaning v ∧ SourceRosterRows p.inputs.source rows) ↔
      ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) v ∧
        rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
        GlobalModel w.rowEdges rows) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,vr,rr⟩ := auth
  rw [vr,rr,← left_value_graph_exact,← roster_model_exact]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
