import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereRead579

/-! Nonselection properties of the focused executable. These are
not the full original-source soundness/completeness proof. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579

theorem receipt_preserves_parent {p : TypedPrefix} {s : Stage} {slot : Nat}
    {w : WhereSeed} {x : Receipt} (got : receiptAt p s slot w = some x) : x.parent = w := by
  cases hr : s.registry[w.registryOrdinal]? with
  | none => simp [receiptAt,hr] at got
  | some r =>
    by_cases h : r.source = w.source ∧ matchesRole p r.declaration.role = true
    · simp [receiptAt,hr,h] at got
      subst x
      rfl
    · simp [receiptAt,hr,h] at got

theorem parents_keep_order (p : TypedPrefix) (s : Stage) (slot : Nat)
    (ws : List WhereSeed) : ((ws.filterMap (receiptAt p s slot)).map Receipt.parent).Sublist ws := by
  induction ws with
  | nil => exact .slnil
  | cons w ws ih =>
    cases hc : receiptAt p s slot w with
    | none =>
      simpa [List.filterMap_cons,hc] using List.Sublist.cons w ih
    | some x =>
      have hpar := receipt_preserves_parent hc
      simpa [List.filterMap_cons,hc,hpar] using List.Sublist.cons_cons w ih

/-- No new parent seed, reordering, or duplicate can be created by
this physical readback. Order is inherited, and the exact C577
static stage has a duplicate-free where-seed list. -/
theorem successful_read_preserves_order_and_distinct_parents {p : TypedPrefix} {s : Stage}
    {xs : List Receipt} (got : atStages p s = some xs) (nd : s.whereSeeds.Nodup) :
    (xs.map Receipt.parent).Sublist s.whereSeeds ∧ (xs.map Receipt.parent).Nodup := by
  unfold atStages at got
  cases ha : argument p.call.receiverSlot p.call.listCtor p.equations with
  | none => simp [ha] at got
  | some slot =>
    have e : s.whereSeeds.filterMap (receiptAt p s slot) = xs := by simpa [ha] using got
    have sl := e ▸ parents_keep_order p s slot s.whereSeeds
    exact ⟨sl,sl.nodup nd⟩

/-- A static certificate flag cannot change which original location
was read. This is not a theorem about dynamic result certification. -/
def reflag (s : Stage) (b : RegistryReceipt → Bool) : Stage :=
  {s with registry := s.registry.map (fun r => {r with certified := b r})}

theorem receipt_is_independent_of_static_flag (p : TypedPrefix) (s : Stage)
    (b : RegistryReceipt → Bool) (slot : Nat) (w : WhereSeed) :
    receiptAt p (reflag s b) slot w = receiptAt p s slot w := by
  simp only [receiptAt,reflag,List.getElem?_map]
  cases s.registry[w.registryOrdinal]? <;> rfl

theorem read_is_independent_of_static_flags (p : TypedPrefix) (s : Stage)
    (b : RegistryReceipt → Bool) : atStages p (reflag s b) = atStages p s := by
  unfold atStages
  have h : receiptAt p (reflag s b) = receiptAt p s := by
    funext slot w
    exact receipt_is_independent_of_static_flag p s b slot w
  rw [h]
  rfl

/-- Exact lexical membership for a method, independent of candidate
checking. The converse starts with the written role at its ordinal. -/
theorem written_method_role_exact {f : File} {c : Call} {i : Nat} {n : String} :
    (i,n) ∈ methodRoles f c ↔ RoleAt f i n c.method := by
  constructor
  · intro h
    obtain ⟨s,b,recv,sig,atRole,written⟩ := Items576.methodRole_written_row h
    refine ⟨b,recv,sig,?_⟩
    simp only [atStmt,atRole,Option.map_some,written]
  · rintro ⟨b,recv,sig,h⟩
    obtain ⟨s,loc,raw⟩ := Raw576.original_get_row h
    have listed : (i,n,c.method) ∈ RoleRows f := by
      unfold RoleRows
      apply List.mem_filterMap.mpr
      exact ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [raw]⟩
    unfold methodRoles
    exact List.mem_filterMap.mpr ⟨(i,n,c.method),listed,by simp⟩

theorem matches_role_exact {f : File} {q : Nat} {c : Call} {p : TypedPrefix}
    (typed : ExactCallTyping f q c p.call) (r : Nat) :
    matchesRole p (key r) = true ↔ ∃ n, RoleAt f r n c.method := by
  unfold matchesRole
  rw [typed.allWrittenRoleCandidates,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,n⟩,m,h⟩
    have eq : key i = key r := beq_iff_eq.mp h
    have id : i = r := Nat.add_right_cancel eq
    subst i
    exact ⟨n,written_method_role_exact.mp m⟩
  · rintro ⟨n,m⟩
    exact ⟨(r,n),written_method_role_exact.mpr m,by simp⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
