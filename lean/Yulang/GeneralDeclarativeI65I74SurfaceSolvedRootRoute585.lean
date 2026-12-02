import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingSupply584

/-! The scoped solved root router consumes a single written tape.
Its rows come from the actual registry and lexical probe list. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583 SolvedReceiver584
open S3.NominalWhere579 (written_method_role_exact)

def markOf (rg : RegistryReceipt) (ord : Nat) (ps : List Probe) : Option Mark :=
  if !rg.certified then some .unconfirmed else
  match rg.declaration.head with
  | [.app k [.var v]] =>
    if k = listKey ∧ v = key rg.source then
      match rg.whereClause with
      | none => some .captureReady
      | some _ => (probeForParent ps ord rg.source).map .reachedK2
    else none
  | [.app k []] => if 16 ≤ k then some .namedMismatch else none
  | _ => none

def routeRows (root receiver point : Nat) (ps : List Probe) :
    List (RegistryReceipt × Nat) → Option (List Row)
  | [] => some []
  | (rg,j)::xs => do
    if rg.declaration.role = key root then
      let m ← markOf rg j ps
      let tail ← routeRows root receiver point ps xs
      return ⟨j,rg.source,key root,receiver,point,m⟩ :: tail
    else routeRows root receiver point ps xs

def outcomeOf (rows : List Row) : Outcome :=
  match rows.filterMap reached with
  | b::bs => .reachedK2 (b::bs)
  | [] =>
    match rows.filterMap ready with
    | [i] => if rows.all (fun row => confirmed row.mark) then .uniqueWhereFree i
      else .noPositiveVerdict
    | _ => .noPositiveVerdict

def routeWrittenSolvedRoot (t : Tape) : Option Routing := do
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let (root,_) ← p.call.rootRole
  let (a,s) ← inferWrittenRecursiveScheme t
  let (_,ps) ← scanWrittenSolvedWhere t
  let _ ← readWrapper p a s
  let rows ← routeRows root p.call.receiverSlot a.itemSlot ps st.registry.zipIdx
  return ⟨rows,outcomeOf rows⟩

theorem produced_outcome_fits (rows : List Row) : OutcomeFits (outcomeOf rows) rows := by
  unfold outcomeOf
  cases h : rows.filterMap reached with
  | cons b bs => simp [OutcomeFits,h]
  | nil =>
    cases w : rows.filterMap ready with
    | nil => simp [OutcomeFits,h,w]
    | cons i tail =>
      cases tail with
      | cons j tail => simp [OutcomeFits,h,w]
      | nil =>
        by_cases ok : rows.all (fun row => confirmed row.mark) = true
        · simpa [OutcomeFits,h,w,ok] using List.all_eq_true.mp ok
        · simp only [ite_eq_right ok]
          refine ⟨h,?_⟩
          rintro ⟨_,_,each⟩
          exact ok (List.all_eq_true.mpr each)

private theorem returned_probe_has_original_root
    {f : File} {q root : Nat} {n : String} {c : Call} {a : ValueComponent} {s : Scheme} {b : Probe}
    (rt : RootRole f c root n) (hb : WrittenProbe f q c a s b) :
    b.receipt.parentRole = key root := by
  obtain ⟨d,k,_,atRole,_,eq⟩ := hb.1.2.1
  have m := written_method_role_exact.mpr atRole
  rw [rt] at m
  have eqk := congrArg Prod.fst (List.mem_singleton.mp m)
  exact eq.trans (congrArg key eqk)

theorem actual_row_produces_its_own_exact_mark
    {f : File} {q root j : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {st : Stage} {rg : RegistryReceipt} {ps : List Probe}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (es : ExactStage f q c p st) (atRow : st.registry[j]? = some rg)
    (role : rg.declaration.role = key root)
    (scan : scanWrittenSolvedWhere t = some (componentOfPrefix p r,ps)) :
    let a := componentOfPrefix p r
    let s := fromKnownCache a
    ∃ m, markOf rg j ps = some m ∧
      OriginalRow f q c root p st a s ⟨j,rg.source,key root,p.call.receiverSlot,a.itemSlot,m⟩ := by
  dsimp
  obtain ⟨d,loc,reg,_,clause⟩ := es.exactRegistry j rg atRow
  obtain ⟨head,typed,reflHead⟩ := reg.2.2.1
  let pack := fun m : Mark => (⟨j,rg.source,key root,p.call.receiverSlot,(componentOfPrefix p r).itemSlot,m⟩ : Row)
  have start : ∀ m, (match m with
    | .unconfirmed => rg.certified = false
    | .namedMismatch => rg.certified = true ∧ ∃ n, d.head = .named n
    | .captureReady => rg.certified = true ∧ (∃ v, d.head = .list v) ∧ d.prereq = none ∧
        rg.declaration.head = [.app listKey [.var (key rg.source)]]
    | .reachedK2 b => rg.certified = true ∧ (∃ v, d.head = .list v) ∧
        rg.declaration.head = [.app listKey [.var (key rg.source)]] ∧
        WrittenProbe f q c (componentOfPrefix p r) (fromKnownCache (componentOfPrefix p r)) b ∧
        b.receipt.parent.registryOrdinal = j ∧ b.receipt.parent.source = rg.source ∧
        b.receipt.parentRole = key root ∧ b.receipt.pointSlot = (componentOfPrefix p r).itemSlot) →
      OriginalRow f q c root p st (componentOfPrefix p r) (fromKnownCache (componentOfPrefix p r)) (pack m) :=
    fun m mSpec => ⟨rg,d,atRow,loc,rfl,role,rfl,rfl,rfl,mSpec⟩
  cases sure : rg.certified with
  | false =>
    exact ⟨.unconfirmed,by simp [markOf,sure],start _ sure⟩
  | true =>
    cases h : d.head with
    | named n =>
      rw [h] at typed
      obtain ⟨i,_,e⟩ := typed
      have hi : 16 ≤ key i := Nat.le_add_left _ _
      exact ⟨.namedMismatch,by simp [markOf,sure,reflHead,e,hi],start _ ⟨sure,n,h⟩⟩
    | list v =>
      have hh : rg.declaration.head = [.app listKey [.var (key rg.source)]] := by
        rw [h] at typed
        rw [reflHead,typed]
      cases wc : rg.whereClause with
      | none =>
        exact ⟨.captureReady,by simp [markOf,sure,hh,wc],start _ ⟨sure,⟨v,h⟩,clause ▸ wc,hh⟩⟩
      | some cl =>
        obtain ⟨bs,b,bsScan,found,bSpec,_⟩ :=
          each_written_where_can_be_joined_by_its_own_source_and_ordinal sc ca em rt raw es atRow role wc
        have e : ps = bs := (Prod.mk.inj (Option.some.inj (scan.symm.trans bsScan))).2
        subst bs
        unfold probeForParent at found
        have keyEq : b.receipt.parent.registryOrdinal = j ∧ b.receipt.parent.source = rg.source := by
          simpa using List.find?_some found
        have bPoint := bSpec.2.1.symm.trans bSpec.2.2.1
        exact ⟨.reachedK2 b,by simpa [markOf,sure,hh,wc,probeForParent] using congrArg (Option.map Mark.reachedK2) found,
          start _ ⟨sure,⟨v,h⟩,hh,bSpec,keyEq.1,keyEq.2,returned_probe_has_original_root rt bSpec,bPoint⟩⟩


private theorem ordered_rows_from_original_entries
    {f : File} {q root : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {st : Stage} {ps : List Probe}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (es : ExactStage f q c p st)
    (scan : scanWrittenSolvedWhere t = some (componentOfPrefix p r,ps))
    (xs : List (RegistryReceipt × Nat))
    (atRow : ∀ x ∈ xs, st.registry[x.2]? = some x.1) :
    let a := componentOfPrefix p r
    let s := fromKnownCache a
    ∃ ys, routeRows root p.call.receiverSlot a.itemSlot ps xs = some ys ∧
      ys.map rowAddress = xs.filterMap (fun (rg,j) =>
        if rg.declaration.role = key root then some (j,rg.source) else none) ∧
      ∀ y ∈ ys, OriginalRow f q c root p st a s y := by
  dsimp
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons entry tl ih =>
    obtain ⟨rg,j⟩ := entry
    obtain ⟨rest,run,addr,orig⟩ := ih (fun x mem => atRow x (List.mem_cons_of_mem _ mem))
    by_cases role : rg.declaration.role = key root
    · obtain ⟨m,mark,head⟩ := actual_row_produces_its_own_exact_mark sc ca em rt raw es
        (atRow (rg,j) List.mem_cons_self) role scan
      let row : Row := ⟨j,rg.source,key root,p.call.receiverSlot,(componentOfPrefix p r).itemSlot,m⟩
      refine ⟨row::rest,?_,?_,?_⟩
      · simp [routeRows,role,mark,run,row]
      · simp [rowAddress,row,role,addr]
      · intro y mem
        rcases List.mem_cons.mp mem with h | h
        · subst y
          exact head
        · exact orig y h
    · exact ⟨rest,by simp [routeRows,role,run],by simpa [role] using addr,orig⟩

/-- The actual source, with no caller-supplied rows or certificates,
runs the executable router and satisfies the original frozen relation. -/
theorem actual_written_root_routes_exactly
    {f : File} {q root : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r) :
    ∃ (a : ValueComponent) (s : Scheme) (st : Stage) (g : CommonRoleRegularGraph.Graph 4) (out : Routing),
      routeWrittenSolvedRoot t = some out ∧ inferWrittenRecursiveScheme t = some (a,s) ∧
      Lower578.lower t = some st ∧ ExactStage f q c p st ∧
      readWrapper p a s = some g ∧ g receiverNode = .nominal listKey [embed itemNode] ∧
      (¬ ∃ n ∈ CommonRoleRegularGraph.successors g receiverNode,
        FiniteWorklist.Path (CommonRoleRegularGraph.successors g) n receiverNode) ∧
      out.rows.map rowAddress = registryAddresses root st ∧
      (∀ x ∈ out.rows, OriginalRow f q c root p st a s x) ∧ OutcomeFits out.outcome out.rows := by
  obtain ⟨p0,st,p0Low,_,stLow,es⟩ := Lower578.exact_lower_of_source sc ca raw.tape
  have sameP := Option.some.inj (p0Low.symm.trans raw.executablePrefix)
  subst p0
  have role := (raw.prefixExact.exactOccurrence.uniqueRootRole root name).mpr rt
  obtain ⟨xs,_,scan,_⟩ := exact_source_read_and_solver_certify_every_probe sc ca em raw
  obtain ⟨ys,run,addr,orig⟩ := ordered_rows_from_original_entries sc ca em rt raw es scan
    st.registry.zipIdx (fun _ mem => List.mem_zipIdx_iff_getElem?.mp mem)
  let a := componentOfPrefix p r
  let s := fromKnownCache a
  have infer := written_source_executes_the_real_solver raw
  have wrapEq := wrapper_comes_from_first_actual_receiver_equation raw
  refine ⟨a,s,st,wrap s listKey,⟨ys,outcomeOf ys⟩,?_,infer,stLow,es,wrapEq,rfl,
    wrapper_is_not_on_a_nonempty_path_to_itself _ _,addr,orig,produced_outcome_fits _⟩
  simp [routeWrittenSolvedRoot,raw.executablePrefix,stLow,role,infer,scan,wrapEq,run]

theorem unchanged_surface_solved_root_routing_goal_holds :
    SurfaceSolvedRootRoutingGoal584 := by
  refine ⟨routeWrittenSolvedRoot,?_⟩
  intro f q c t p r root name sc ca em rt raw
  exact actual_written_root_routes_exactly sc ca em rt raw

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
