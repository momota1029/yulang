import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleOrder613

/-! At the byte boundary a singleton of genuine implementation seats
identifies the one written role. The full ordered collection is audited
elsewhere; this path uses only the one live role row. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 Canonical610 Routed611

private theorem prepare_success_recovers_input_file
    {b : ByteArray} {q : Nat} {p : Prepared} (h : prepareOriginal b q = some p) :
    AuthoredFile b p.origins.file := by
  cases lex : recoverLexicalTransfer b with
  | none => simp [prepareOriginal,lex] at h
  | some orig =>
    cases decls : S3.lowerOriginal b with
    | none => simp [prepareOriginal,lex,decls] at h
    | some d =>
      cases rules : S4.lowerOriginal b q with
      | none => simp [prepareOriginal,lex,decls,rules] at h
      | some s =>
        cases solved : solveAssignment s bottomParams with
        | none => simp [prepareOriginal,lex,decls,rules,solved] at h
        | some m =>
          have same : (⟨orig,d,s,m⟩ : Prepared) = p := by
            simpa [prepareOriginal,lex,decls,rules,solved] using h
          subst p
          exact (recoverLexicalTransfer_iff_original_reference.mp lex).1

private theorem roster_reads_its_preparation_and_call
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (h : rosterOriginal b q = some (p,ss)) :
    prepareOriginal b q = some p ∧ ∃ c, CallAt p.origins.file q c := by
  cases prep : prepareOriginal b q with
  | none => simp [rosterOriginal,prep] at h
  | some x =>
    cases written : atStmt x.origins.file q with
    | none => simp [rosterOriginal,prep,written] at h
    | some stmt =>
      cases stmt <;> simp [rosterOriginal,prep,written] at h
      rename_i c
      obtain ⟨same, _⟩ := h
      subst p
      exact ⟨rfl,c,written⟩

theorem actual_roster_recovers_authored_file_call_and_exactness
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (h : rosterOriginal b q = some (p,ss)) :
    AuthoredFile b p.origins.file ∧
      ∃ c, CallAt p.origins.file q c ∧ ExactOriginalRoster b p.origins.file q c p ss := by
  obtain ⟨prep,c,call⟩ := roster_reads_its_preparation_and_call h
  have auth := prepare_success_recovers_input_file prep
  obtain ⟨p',ss',h',exactRoster⟩ := S5.unchanged_scoped_s5_original_list_roster_holds
    b p.origins.file q c auth call
  obtain ⟨ep,es⟩ := Prod.mk.inj (Option.some.inj (h'.symm.trans h))
  subst p'
  subst ss'
  exact ⟨auth,c,call,exactRoster⟩

theorem one_actual_implementation_has_exactly_its_one_original_role
    {b : ByteArray} {q : Nat} {p : Prepared} {s : Seat} {c : Call}
    (h : rosterOriginal b q = some (p,[s])) (call : CallAt p.origins.file q c) :
    ∃ r, atStmt p.origins.file s.roleOwner = some (.role r) ∧
      I116.eligibleRoles p.origins.file c = [(s.roleOwner,r)] := by
  obtain ⟨_,c',sameCall,exactRoster⟩ := actual_roster_recovers_authored_file_call_and_exactness h
  have eq : c' = c := Stmt.call.inj (Option.some.inj (sameCall.symm.trans call))
  subst c'
  obtain ⟨r,_,_,atRole,_,_,_,_,_,_⟩ := (exactRoster.membership s).mp List.mem_cons_self
  refine ⟨r,atRole,?_⟩
  rw [←exact_roster_reconstructs_the_full_ordered_authored_role_list exactRoster]
  simp [rolesFromRoster,orderedRoleOwners,insertRoleOwner,
    authored_role_row_read_matches_its_exact_statement atRole]

structure IndexedEntry where
  entry : PreparedEntry
  role : Role

/-- The caller provides bytes and a statement index, never a role claim.
Read one physical role row only after the real roster is a singleton. -/
def readIndexedEntry (b : ByteArray) (q : Nat) : Option IndexedEntry := do
  let (p,ss) ← rosterOriginal b q
  let [s] := ss | none
  let .call c ← atStmt p.origins.file q | none
  let .role r ← atStmt p.origins.file s.roleOwner | none
  return ⟨⟨p,s,c⟩,r⟩

theorem indexed_entry_keeps_exactly_the_old_prepared_entry (b : ByteArray) (q : Nat) :
    (readIndexedEntry b q).map IndexedEntry.entry = readPreparedEntry b q := by
  cases h : rosterOriginal b q with
  | none => simp [readIndexedEntry,readPreparedEntry,h]
  | some x =>
    obtain ⟨p,ss⟩ := x
    cases ss with
    | nil => simp [readIndexedEntry,readPreparedEntry,h]
    | cons s rest =>
      cases rest with
      | cons next tail => simp [readIndexedEntry,readPreparedEntry,h]
      | nil =>
        obtain ⟨_,c,call,_⟩ := actual_roster_recovers_authored_file_call_and_exactness h
        obtain ⟨r,atRole,roleList⟩ := one_actual_implementation_has_exactly_its_one_original_role h call
        change atStmt p.origins.file q = some (.call c) at call
        simp [readIndexedEntry,readPreparedEntry,h,call,atRole,roleList]

theorem indexed_entry_reads_a_real_role_and_preserves_the_singleton_source_gate
    {b : ByteArray} {q : Nat} {e : IndexedEntry} (h : readIndexedEntry b q = some e) :
    readPreparedEntry b q = some e.entry ∧
      atStmt e.entry.before.origins.file e.entry.root.roleOwner = some (.role e.role) ∧
      I116.eligibleRoles e.entry.before.origins.file e.entry.call = [(e.entry.root.roleOwner,e.role)] := by
  have old : readPreparedEntry b q = some e.entry := by
    rw [←indexed_entry_keeps_exactly_the_old_prepared_entry,h]
    rfl
  obtain ⟨_,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster old
  obtain ⟨r,atRole,roleList⟩ := one_actual_implementation_has_exactly_its_one_original_role ready call
  have written : r = e.role := by
    have read : readIndexedEntry b q = some ⟨e.entry,r⟩ := by
      change atStmt e.entry.before.origins.file q = some (.call e.entry.call) at call
      have entryComponents : (⟨e.entry.before,e.entry.root,e.entry.call⟩ : PreparedEntry) = e.entry := by cases e.entry <;> rfl
      simp [readIndexedEntry,ready,call,atRole,entryComponents]
    exact congrArg IndexedEntry.role (Option.some.inj (read.symm.trans h))
  subst r
  exact ⟨old,atRole,roleList⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
