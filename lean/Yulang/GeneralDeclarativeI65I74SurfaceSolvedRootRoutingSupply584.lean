import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingGoal584
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereParentLink584

/-! Necessary supply for the frozen next route. The independently
located where proof comes from the same actual registry row and the
exact lexical list; no election or verdict is constructed here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583
open S3.NominalWhere579 (Receipt Original read written_method_role_exact)

private theorem role_key_injective : Function.Injective key := by
  intro x y same
  unfold key at same
  omega

private theorem role_location_unique_written_names
    {f : File} {i : Nat} {u v m n : String}
    (first : RoleAt f i u m) (second : RoleAt f i v n) : u = v ∧ m = n := by
  obtain ⟨b1,r1,s1,e1⟩ := first
  obtain ⟨b2,r2,s2,e2⟩ := second
  have e := Statement.role.inj (Option.some.inj (e1.symm.trans e2))
  exact ⟨e.1,e.2.2.2.1⟩

private theorem original_bound_written_where_uses_the_actual_list_binder
    {f : File} {ord src : Nat} {d : Impl} {cl : Located Clause}
    (scope : SyntaxScope f) (loc : LookupImpl f ord src d) (pr : d.prereq = some cl) :
    d.head = .list cl.value.binder := by
  obtain ⟨row,idx,tag⟩ := Emit574.registry_entry_source loc
  have mem : (row,src) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr idx
  unfold SyntaxScope at scope
  simp only [Bool.and_eq_true_iff] at scope
  have binds := List.all_eq_true.mp scope.1.1.2 (row,src) mem
  change Binds f src row.value = true at binds
  rw [tag] at binds
  cases hd : d.head with
  | named n => simp [Binds,hd,pr] at binds
  | list v =>
    have guard : v = cl.value.binder := by
      simp [Binds,hd,pr] at binds
      exact binds.1.2.1.symm
    rw [guard]

theorem exact_same_role_written_where_supplies_its_own_lexical_receipt
    {f : File} {q root ord : Nat} {name : String} {c : Call}
    {p : TypedPrefix} {st : Stage} {rg : RegistryReceipt} {cl : Located Clause}
    (scope : SyntaxScope f) (rootAt : RootRole f c root name)
    (stage : ExactStage f q c p st) (atRow : st.registry[ord]? = some rg)
    (sameRole : rg.declaration.role = key root) (pr : rg.whereClause = some cl) :
    ∃ b : Receipt, Original f q c b ∧ b.parent.registryOrdinal = ord ∧ b.parent.source = rg.source ∧
      b.parent.clauseSpan = cl.span ∧ b.parentRole = key root := by
  obtain ⟨d,loc,row,_,w⟩ := stage.exactRegistry ord rg atRow
  have writtenPr : d.prereq = some cl := w.symm.trans pr
  obtain ⟨owner,typed,roleEq⟩ := row.2.1
  have exactOwner : owner = root := role_key_injective (roleEq.symm.trans sameRole)
  subst owner
  have lexical : RoleAt f root name c.method := by
    apply written_method_role_exact.mp
    rw [rootAt]
    exact List.mem_cons_self
  have methodEq := (role_location_unique_written_names typed lexical).2
  have req := row.2.2.2.1
  unfold RequirementsOf at req
  rw [writtenPr] at req
  obtain ⟨child,childAt,_⟩ := req
  let w : WhereSeed := ⟨ord,rg.source,cl.span,child,key rg.source⟩
  let b : Receipt := ⟨w,key root,0,0,0,receiverType q,itemType q,[q,0]⟩
  refine ⟨b,?_,rfl,rfl,rfl,rfl⟩
  refine ⟨⟨d,cl,loc,writtenPr,rfl,childAt,
    original_bound_written_where_uses_the_actual_list_binder scope loc writtenPr,rfl⟩,
    ⟨d,root,loc,methodEq ▸ typed,methodEq,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem each_written_where_can_be_joined_by_its_own_source_and_ordinal
    {f : File} {q root ord : Nat} {name : String} {c : Call}
    {t : Tape} {p : TypedPrefix} {r : RecTyping} {st : Stage}
    {rg : RegistryReceipt} {cl : Located Clause}
    (scope : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rootAt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (stage : ExactStage f q c p st) (atRow : st.registry[ord]? = some rg)
    (sameRole : rg.declaration.role = key root) (pr : rg.whereClause = some cl) :
    let a := componentOfPrefix p r
    ∃ (ps : List Probe) (b : Probe), scanWrittenSolvedWhere t = some (a,ps) ∧
      probeForParent ps ord rg.source = some b ∧
      WrittenProbe f q c a (fromKnownCache a) b ∧ b.receipt.parent.clauseSpan = cl.span := by
  obtain ⟨orig,written,ordinal,src,span,_⟩ :=
    exact_same_role_written_where_supplies_its_own_lexical_receipt scope rootAt stage atRow sameRole pr
  obtain ⟨xs,_,scanned,every⟩ := exact_source_read_and_solver_certify_every_probe scope ca em raw
  have writtenFields := written
  obtain ⟨_,_,_,_,_,_,point,_⟩ := writtenFields
  let a := componentOfPrefix p r
  let b := expectedProbe a orig
  have solved : WrittenProbe f q c a (fromKnownCache a) b :=
    independently_written_probe_at_the_exact_point written
      (point.trans raw.prefixExact.exactOccurrence.itemSlot.symm)
      (component_of_written_payload_has_distinct_physical_nodes raw)
  have found := (probeForParent_exact scope (xs.map (expectedProbe a))
    (fun x m => (every x).mp m) ord rg.source b).mpr ⟨(every b).mpr solved,ordinal,src⟩
  exact ⟨_,b,scanned,found,solved,span⟩

theorem where_free_original_parent_cannot_acquire_another_parents_probe
    {f : File} {q ord : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    {st : Stage} {rg : RegistryReceipt} {ps : List Probe}
    (scope : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (raw : WrittenPayload f q c t p r)
    (stage : ExactStage f q c p st) (atRow : st.registry[ord]? = some rg)
    (noWhere : rg.whereClause = none)
    (observed : scanWrittenSolvedWhere t = some (componentOfPrefix p r,ps)) :
    probeForParent ps ord rg.source = none := by
  obtain ⟨xs,_,scanned,every⟩ := exact_source_read_and_solver_certify_every_probe scope ca em raw
  have same := (Prod.mk.inj (Option.some.inj (observed.symm.trans scanned))).2
  subst ps
  obtain ⟨d,source,_,_,pr⟩ := stage.exactRegistry ord rg atRow
  cases h : probeForParent (xs.map (expectedProbe (componentOfPrefix p r))) ord rg.source with
  | none => rfl
  | some b =>
    obtain ⟨mem,ordinal,owner⟩ := (probeForParent_exact scope _
      (fun x m => (every x).mp m) ord rg.source b).mp h
    have original := ((every b).mp mem).1.1
    obtain ⟨d',cl,loc,clause,_,_,_,_⟩ := original
    rw [ordinal,owner] at loc
    unfold LookupImpl at source loc
    have sameD := (Prod.mk.inj (Option.some.inj (loc.symm.trans source))).1
    subst d'
    rw [noWhere,clause] at pr
    contradiction

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
