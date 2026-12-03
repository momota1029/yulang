import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootGuard606

/-! A source-side completeness bridge against I116's separate authored
selection. Passing this root gate does not yet establish any output
agreement, dictionary, raw write, release or full A2 acceptance. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (Located)
open DemandGate Payload

private theorem authored_role_entry_is_its_written_statement
    {f : File} {i j : Nat} {r : Role}
    (h : I116.authoredRoleAt f i = some (j,r)) :
    atStmt f j = some (.role r) := by
  unfold I116.authoredRoleAt at h
  cases atIndex : f.rows[i]? with
  | none => simp [atIndex] at h
  | some original =>
    cases stmt : original.value with
    | role value =>
      simp [atIndex,stmt] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [atStmt,atIndex,stmt]
    | enum | impl | recursive | call => simp [atIndex,stmt] at h

private theorem reference_pick_retains_its_original_ordinary_root
    {f : File} {c : Call} {chosen : Pick}
    (ran : I116.sourceHeadPick f c = some chosen) :
    ∃ (j : Nat) (r : Role), (j,r) ∈ I116.eligibleRoles f c ∧
      chosen.root ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) ∧
      (chosen.root.declaration.whereClause = none ∨ ∃ n t, c.operand = .variant n t) := by
  unfold I116.sourceHeadPick at ran
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at ran
  | cons first tail =>
    cases tail with
    | cons second rest => simp [roles] at ran
    | nil =>
      obtain ⟨j,r⟩ := first
      cases roots : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) with
      | nil => simp [roles,roots] at ran
      | cons root others =>
        cases others with
        | cons other more => simp [roles,roots] at ran
        | nil =>
          cases w : root.declaration.whereClause with
          | none =>
            simp [roles,roots,w] at ran
            subst chosen
            exact ⟨j,r,by simp,by rw [roots]; simp,Or.inl w⟩
          | some wh =>
            cases item : c.operand with
            | recCall n x => simp [roles,roots,w,item] at ran
            | variant n t =>
              cases children : (I116.authoredEntries f).filter
                  (fun a => a.declaration.role == wh.role && a.declaration.head == .named n) with
              | nil => simp [roles,roots,w,item,children] at ran
              | cons leaf rest =>
                cases rest with
                | nil =>
                  simp [roles,roots,w,item,children] at ran
                  subst chosen
                  exact ⟨j,r,by simp,by rw [roots]; simp,Or.inr ⟨n,t,rfl⟩⟩
                | cons other more => simp [roles,roots,w,item,children] at ran

theorem independent_i116_pick_supplies_its_direct_written_root_seat
    {f : File} {c : Call} {chosen : Pick}
    (ran : I116.sourceHeadPick f c = some chosen) :
    ∃ j, atStmt f chosen.root.source = some (.impl chosen.root.declaration) ∧
      WrittenListSeat f c ⟨j,chosen.root.source,chosen.root.ordinal⟩ ∧
      (chosen.root.declaration.whereClause = none ∨ ∃ n t, c.operand = .variant n t) := by
  obtain ⟨j,r,roleMem,rootMem,either⟩ := reference_pick_retains_its_original_ordinary_root ran
  obtain ⟨roleRows,roleHead⟩ := List.mem_filter.mp roleMem
  obtain ⟨k,_,rh⟩ := List.mem_filterMap.mp roleRows
  have roleAt := authored_role_entry_is_its_written_statement rh
  have meth : r.method = c.method := by
    have := (Bool.and_eq_true_iff.mp roleHead).1
    simpa using this
  obtain ⟨roots,filtered⟩ := List.mem_filter.mp rootMem
  obtain ⟨i,_,ia⟩ := List.mem_filterMap.mp roots
  obtain ⟨rootLoc,source,ordinal⟩ := S3.exact_impl_entry_has_written_source ia
  have atRoot : atStmt f chosen.root.source = some (.impl chosen.root.declaration) := by
    simp [atStmt,source,rootLoc]
  have ok : chosen.root.declaration.role = r.name ∧ chosen.root.declaration.method = c.method ∧
      isListHead chosen.root.declaration.head = true := by
    simpa [I116.appliesToReceiver,and_assoc] using filtered
  cases head : chosen.root.declaration.head with
  | named _ => simp [head,isListHead] at ok
  | list v => exact ⟨j,atRoot,⟨r,chosen.root.declaration,v,roleAt,atRoot,meth,ok.2.1,ok.1,head,
      by
        change chosen.root.ordinal = I116.priorImplCount f chosen.root.source
        rw [source]
        exact ordinal⟩,either⟩

/-- Any actual I116 source pick (even one whose later literal output
might mismatch) passes the scoped pre-head root gate. -/
theorem independent_i116_source_pick_survives_the_scoped_root_gate
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {chosen : Pick}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (sourcePick : I116.sourceHeadPick f c = some chosen) :
    ∃ old, guardOriginalFirstProbe b q = some (.ordinaryProbe old) ∧ runOriginal b q = some old := by
  obtain ⟨j,originalRoot,writtenRoot,either⟩ := independent_i116_pick_supplies_its_direct_written_root_seat sourcePick
  obtain ⟨p,seats,reached,flag,observed,_,exactRoster,_,_,run,meaning⟩ :=
    original_file_root_gate_precedes_the_ordinary_first_probe b f q c auth call
  cases observed with
  | ordinaryProbe old => exact ⟨old,run,meaning.2.1⟩
  | stopsAtRecursiveRoot d h step =>
    cases reached with
    | none => exact False.elim meaning
    | some reachedData =>
      obtain ⟨d',h'⟩ := reachedData
      cases flag with
      | none => exact False.elim meaning
      | some bit =>
        cases bit with
        | false => exact False.elim meaning
        | true =>
          obtain ⟨sameD,sameH,rec,_,exactRoot⟩ := meaning
          subst d'
          subst h'
          obtain ⟨i,l,e,port,physical⟩ := rec
          subst h
          obtain ⟨one,⟨w,stamp⟩,exactOuter,_,_⟩ := exactRoot
          rcases either with without | ⟨n,t,named⟩
          · have inRuntime := (exactRoster.membership _).mpr writtenRoot
            rw [one] at inRuntime
            have sameSeat : (⟨j,chosen.root.source,chosen.root.ordinal⟩ : Seat) = d.parent := by
              simpa using inRuntime
            have rootSource : chosen.root.source = d.parent.implOwner := congrArg Seat.implOwner sameSeat
            rw [rootSource] at originalRoot
            obtain ⟨_,_,_,_,_,receipt,_⟩ := stamp
            obtain ⟨orig,atOrig,hasWhere⟩ := receipt.body
            have current : atStmt f d.parent.implOwner = some (.impl orig) := by simp [atStmt,atOrig]
            have shape := Stmt.impl.inj (Option.some.inj (originalRoot.symm.trans current))
            rw [← shape,without] at hasWhere
            contradiction
          · obtain ⟨r,x,_,_,_,asRec,_,_,_,_,_⟩ := exactOuter
            rw [named] at asRec
            contradiction


/-- The existing exact I116 positive-reference premise has no false
rejection at this root gate. The later positive output flow still
needs to be constructed. -/
theorem i116_reference_positive_is_not_rejected_at_the_scoped_root_gate
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {pick : Pick} {after : After}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : I116.SourceAccepts f c pick after) :
    ∃ old, guardOriginalFirstProbe b q = some (.ordinaryProbe old) ∧ runOriginal b q = some old := by
  cases ran : I116.sourceHeadPick f c with
  | none => simp [I116.SourceAccepts,I116.sourceOutcome,ran] at accepted
  | some actual => exact independent_i116_source_pick_survives_the_scoped_root_gate auth call ran

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
