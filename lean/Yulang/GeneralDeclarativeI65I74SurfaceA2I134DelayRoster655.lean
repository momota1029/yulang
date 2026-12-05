import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayRun655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

/-- Syntax-only admission. Delayed readiness is not computed here. -/
def readAdmission655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead) (ws : List WhereAt) :
    Option (Option DemandPair655) :=
  if ws.all (fun w => checkWhereScope rs h w.clause) then some none
  else (readDemandPair655 files rs h ws).map some

def WhereAdmissionWritten655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead)
    (ws : List WhereAt) : Option DemandPair655 → Prop
  | none => ∀ w ∈ ws, WhereLexicallyScoped rs h w.clause
  | some plan => DemandPairWritten655 files rs h ws plan

theorem delayed_and_legacy_admissions_disjoint655 {files : List OriginalFile} {rs : List Role2}
    {h : HeadRead} {ws : List WhereAt} {p : DemandPair655}
    (gen : DemandPairWritten655 files rs h ws p)
    (notGen : ∀ w ∈ ws, WhereLexicallyScoped rs h w.clause) : False := by
  have m : p.provider ∈ ws := by rw [gen.1]; exact List.mem_cons_self
  have test := (notGen p.provider m).2.1
  have named := gen.2.1.2.2.1
  simp [nonGeneratingWhere,named] at test

theorem where_admission_exact655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead)
    (ws : List WhereAt) (x : Option DemandPair655) :
    readAdmission655 files rs h ws = some x ↔ WhereAdmissionWritten655 files rs h ws x := by
  have all : (ws.all (fun w => checkWhereScope rs h w.clause)) = true ↔
      ∀ w ∈ ws, WhereLexicallyScoped rs h w.clause := by
    simp only [List.all_eq_true,check_where_scope_exact]
  constructor
  · intro rd
    unfold readAdmission655 at rd
    split at rd
    · rename_i good
      cases Option.some.inj rd
      exact all.mp good
    · obtain ⟨p,pr,eq⟩ := Option.map_eq_some_iff.mp rd
      cases eq
      exact (read_demand_pair_exact655 _ _ _ _ _).mp pr
  · cases x with
    | none =>
      intro old
      simp [readAdmission655,all.mpr old]
    | some p =>
      intro gen
      have no : (ws.all (fun w => checkWhereScope rs h w.clause)) ≠ true :=
        fun old => delayed_and_legacy_admissions_disjoint655 gen (all.mp old)
      simp [readAdmission655,no,(read_demand_pair_exact655 _ _ _ _ _).mpr gen]

structure MixedCandidate655 where
  head : HeadRead
  clauses : List WhereAt
  methods : ImplMethods
  plan : Option DemandPair655
  deriving DecidableEq, Repr

def readMixedCandidate655 (files : List OriginalFile) (e : ReadEntry) (rs : List Role2)
    (a : ArgumentRead) (m : ImplMethods) : Option MixedCandidate655 := do
  let (f,b) ← unique (matchingOriginalRow (staticChildSites e) m)
  let (h,ws) ← readOriginalWhere f b
  if h.head.nominal == a.nominal && decide (FreshHead h) &&
      (unique (rolesNamed rs h.head.role)).any (fun r =>
        r.arity == 2 && r.declaration.method == a.call.method) then
    let plan ← readAdmission655 files rs h ws
    return ⟨h,ws,m,plan⟩
  else none

def MixedCandidateWritten655 (files : List OriginalFile) (e : ReadEntry) (rs : List Role2)
    (a : ArgumentRead) (m : ImplMethods) (u : MixedCandidate655) : Prop :=
  ∃ s, RowsWithMethodsWritten m (staticChildSites e) [s] ∧
    OriginalWhereWritten s.1 s.2 u.head u.clauses ∧
    u.head.head.nominal = a.nominal ∧ FreshHead u.head ∧
    (∃ r, rolesNamed rs u.head.head.role = [r] ∧ r.arity = 2 ∧ r.declaration.method = a.call.method) ∧
    WhereAdmissionWritten655 files rs u.head u.clauses u.plan ∧ u.methods = m

theorem mixed_candidate_exact655 (files : List OriginalFile) (e : ReadEntry) (rs : List Role2)
    (a : ArgumentRead) (m : ImplMethods) (u : MixedCandidate655) :
    readMixedCandidate655 files e rs a m = some u ↔ MixedCandidateWritten655 files e rs a m u := by
  constructor
  · intro read
    unfold readMixedCandidate655 at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨⟨f,b⟩,uniqueRow,⟨h,ws⟩,orig,rest⟩ := read
    dsimp only at rest
    split at rest
    · rename_i ok
      obtain ⟨plan,pr,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,named_role_any_exact] at ok
      exact ⟨(f,b),(rows_with_methods_exact _ _ _).mp ((unique_exact _ _).mp uniqueRow),
        (original_where_exact _ _ _ _).mp orig,ok.1.1,ok.1.2,ok.2,
        (where_admission_exact655 _ _ _ _ _).mp pr,rfl⟩
    · contradiction
  · rintro ⟨⟨f,b⟩,location,whereW,nom,fresh,roleOK,all,which⟩
    have choose := (unique_exact _ _).mpr ((rows_with_methods_exact _ _ _).mpr location)
    have orig := (original_where_exact _ _ _ _).mpr whereW
    have named : (unique (rolesNamed rs u.head.head.role)).any
        (fun r => r.arity == 2 && r.declaration.method == a.call.method) = true := by
      simpa only [named_role_any_exact,Bool.and_eq_true,beq_iff_eq] using roleOK
    have admission := (where_admission_exact655 _ _ _ _ _).mpr all
    cases u with
    | mk h clauses methods plan =>
      dsimp only at *
      subst methods
      simp [readMixedCandidate655,choose,orig,nom,fresh,named,admission]

structure MixedInput655 where
  source : InputRead
  receiver : Shape
  rows : List MixedCandidate655
  deriving DecidableEq, Repr

def MixedInput655.visible (p : MixedInput655) : List (HeadRead × List WhereAt) :=
  (p.rows.filter (fun w => w.head.head.visibility.visible)).map fun w => (w.head,w.clauses)

def readMixedInput655 (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) : Option MixedInput655 := do
  let e ← readEntry files q.path
  let p ← guardedInput files q
  let roles ← (entryRoleBlocks e).mapM fun b => readEntryRole b.text
  let cs ← (binaryStaticImpls m.methods).mapM (readMixedCandidate655 files e roles p.argument)
  if cs.map (·.head) = p.loaded ∧ m.call = p.argument.call ∧ m.callSite = p.argument.callSite then
    let shape ← readReceiverShape e p.argument.call.receiver
    return ⟨p,shape,cs⟩
  else none

def MixedInputWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) (p : MixedInput655) : Prop :=
  SourceIngress files q p.source ∧
  p.rows.map (·.head) = p.source.loaded ∧
  m.call = p.source.argument.call ∧ m.callSite = p.source.argument.callSite ∧
  ∃ e rs, EntryReadWritten files q.path e ∧ EntryRolesWritten (entryRoleBlocks e) rs ∧
    Corresponds (MixedCandidateWritten655 files e rs p.source.argument) (binaryStaticImpls m.methods) p.rows ∧
    ReceiverShapeWritten e p.source.argument.call.receiver p.receiver

theorem mixed_input_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) (p : MixedInput655) :
    readMixedInput655 files q m = some p ↔ MixedInputWritten655 files q m p := by
  constructor
  · intro rd
    unfold readMixedInput655 at rd
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨e,entry,a,ingress,rs,roles,cs,rows,rest⟩ := rd
    split at rest
    · rename_i same
      obtain ⟨x,recv,doneq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj doneq
      have classified := (map_read_exact _ _ (mixed_candidate_exact655 files e rs a.argument)
        (binaryStaticImpls m.methods) cs).mp rows
      exact ⟨(source_ingress_exact _ _ _).mp ingress,same.1,same.2.1,same.2.2,
        e,rs,(direct_entry_exact _ _ _).mp entry,(role_inventory_exact _ _).mp roles,
        classified,(receiver_shape_exact _ _ _).mp recv⟩
    · contradiction
  · rintro ⟨src,eq,call,span,e,rs,entry,roles,rows,recv⟩
    have rsRead := (role_inventory_exact _ _).mpr roles
    have csRead := (map_read_exact _ _ (mixed_candidate_exact655 files e rs p.source.argument)
        (binaryStaticImpls m.methods) p.rows).mpr rows
    have rd := (receiver_shape_exact _ _ _).mpr recv
    cases p
    simp [readMixedInput655,(direct_entry_exact _ _ _).mpr entry,
      (source_ingress_exact _ _ _).mpr src,rsRead,csRead,eq,call,span,rd]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
