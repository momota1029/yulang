import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
set_option linter.unusedSimpArgs false

theorem role_position_iff (f : Source2) (i : Nat) (r : Role2) :
    roleAt2 f i = some r ↔ RoleRowWritten f i r := by
  unfold roleAt2 RoleRowWritten
  cases h : f.rows[i]? with
  | none => simp
  | some d =>
    cases d with
    | impl d => simp
    | role a => simp
    | legacy x =>
      cases x with
      | enum n t => simp
      | impl k => simp
      | role a =>
        constructor
        · intro hr
          have h' : (⟨a,1⟩ : Role2) = r := Option.some.inj hr
          exact Or.inr ⟨by rw [← h'],by rw [← h']⟩
        · rintro (hbad | ⟨ar,hrow⟩)
          · have bad := Option.some.inj hbad
            cases bad
          · have eq := Decl629.role.inj (Row2.legacy.inj (Option.some.inj hrow))
            have h' : (⟨a,1⟩ : Role2) = r := by cases r; simp_all
            exact congrArg some h'

private def roleCandidate (f : Source2) (n : String) (j : Nat) : Option (Nat × Role2) := do
  let r ← roleAt2 f j
  if r.declaration.name == n then some (j,r) else none

theorem roleCandidate_iff (f : Source2) (n : String) (j i : Nat) (r : Role2) :
    roleCandidate f n j = some (i,r) ↔ i = j ∧ RoleRowWritten f j r ∧ r.declaration.name = n := by
  unfold roleCandidate
  constructor
  · intro h
    obtain ⟨v,hv,hit⟩ := Option.bind_eq_some_iff.mp h
    by_cases name : v.declaration.name = n
    · simp [name] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨rfl,(role_position_iff f _ _).mp hv,name⟩
    · simp [name] at hit
  · rintro ⟨rfl,vr,hn⟩
    simp [(role_position_iff f _ _).mpr vr,hn]

/-- The role header used by the paired scan is exactly the unique written
declaration, not a caller-supplied registry selection. -/
theorem multiRole_lookup_iff (f : Source2) (n : String) (j : Nat) (r : Role2) :
    getRole2 f n = some (j,r) ↔ MultiRoleWritten f n j r := by
  let rs := (List.range f.rows.length).filterMap (roleCandidate f n)
  have sort : rs.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap (roleCandidate f n)
    intro a b ab x ax y by'
    obtain ⟨xi,xr⟩ := x
    obtain ⟨yi,yr⟩ := y
    have ex := (roleCandidate_iff f n a xi xr).mp ax
    have ey := (roleCandidate_iff f n b yi yr).mp by'
    exact ex.1 ▸ ey.1 ▸ ab
  have mem (i : Nat) (a : Role2) : (i,a) ∈ rs ↔ RoleRowWritten f i a ∧ a.declaration.name = n := by
    unfold rs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨k,_,h⟩
      obtain ⟨rfl,ha,hn⟩ := (roleCandidate_iff f n k i a).mp h
      exact ⟨ha,hn⟩
    · rintro ⟨ha,hn⟩
      have bound : i < f.rows.length := by
        rcases ha with hh | ⟨_,hh⟩
        · exact (List.getElem?_eq_some_iff.mp hh).choose
        · exact (List.getElem?_eq_some_iff.mp hh).choose
      exact ⟨i,List.mem_range.mpr bound,(roleCandidate_iff f n i i a).mpr ⟨rfl,ha,hn⟩⟩
  change unique rs = some (j,r) ↔ _
  rw [unique_iff_ordered_key rs Prod.fst (· < ·) (fun k => Nat.lt_irrefl k) sort]
  constructor
  · rintro ⟨hm,one⟩
    have h := (mem j r).mp hm
    exact ⟨h.1,h.2,fun k obj row name => one (k,obj) ((mem k obj).mpr ⟨row,name⟩)⟩
  · rintro ⟨rr,hn,one⟩
    exact ⟨(mem j r).mpr ⟨rr,hn⟩,fun (k,obj) hm =>
      one k obj ((mem k obj).mp hm).1 ((mem k obj).mp hm).2⟩

theorem paired_visits_for_written_head {f : Source2} {i ri : Nat} {d : Impl2} {r : Role2}
    {a b : Pat} (x y : InputSite) (h : MultiHeadWritten f i d ri r) (heads : d.heads = [a,b]) :
    ∃ s, matchingSeat f [x,y] i = some s ∧ s.owner = i ∧ s.roleRow = ri ∧
      s.visits.map VisitReceipt.test = [visit a x.shape,visit b y.shape] ∧
      s.visits.map (fun v => (v.position,v.argSite,v.endpoint)) =
        [(x.position,x.bytes,x.actual),(y.position,y.bytes,y.actual)] := by
  have hr := (multiRole_lookup_iff f d.role ri r).mpr h.2.1
  let pp := (headSites f i d).zip [x,y]
  let vs := pp.map fun (p,t) => comparePosition p t
  let cap := if eligible vs then pp.flatMap (fun (p,t) =>
    captured p.pattern t.shape t.position t.bytes []) else []
  let gone := if eligible vs then reachedWhere f i d cap else []
  refine ⟨⟨i,ri,vs,cap,gone⟩,?_,rfl,rfl,?_,?_⟩
  · simp [matchingSeat,h.1,hr,h.2.2.1,h.2.2.2,heads,pp,vs,cap,gone]
  · simp [vs,pp,headSites,heads,List.zipIdx,comparePosition]
  · simp [vs,pp,headSites,heads,List.zipIdx,comparePosition]

theorem computed_seat_has_written_head {f : Source2} {x y : InputSite} {i : Nat} {s : Seat2}
    (h : matchingSeat f [x,y] i = some s) :
    ∃ d ri r a b, MultiHeadWritten f i d ri r ∧ d.heads = [a,b] ∧
      s.owner = i ∧ s.roleRow = ri ∧ s.visits.map VisitReceipt.test = [visit a x.shape,visit b y.shape] ∧
      s.visits.map (fun v => (v.position,v.argSite,v.endpoint)) =
        [(x.position,x.bytes,x.actual),(y.position,y.bytes,y.actual)] := by
  have original := h
  unfold matchingSeat at h
  obtain ⟨row,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases row <;> try contradiction
  rename_i d
  obtain ⟨⟨ri,r⟩,rx,h⟩ := Option.bind_eq_some_iff.mp h
  have rd := (multiRole_lookup_iff f d.role ri r).mp rx
  have method : r.declaration.method = f.consumer.method := by
    by_cases hm : r.declaration.method = f.consumer.method
    · exact hm
    · simp [hm] at h
  have good : r.arity = 2 ∧ d.heads.length = 2 := by
    simp only [method,bne_self_eq_false,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil] at h
    by_cases ha : r.arity = 2
    · by_cases hl : d.heads.length = 2
      · exact ⟨ha,hl⟩
      · simp [ha,hl] at h
    · simp [ha] at h
  have exactHead : MultiHeadWritten f i d ri r := ⟨hr,rd,method,good.1⟩
  obtain ⟨a,b,heads⟩ : ∃ a b,d.heads = [a,b] := by
    cases hs : d.heads with
    | nil => simp [hs] at good
    | cons a as =>
      cases as with
      | nil => simp [hs] at good
      | cons b bs =>
        cases bs with
        | nil => exact ⟨a,b,rfl⟩
        | cons x xs => simp [hs] at good
  obtain ⟨s',rr,own,vri,vt,va⟩ := paired_visits_for_written_head x y exactHead heads
  have ss := Option.some.inj (original.symm.trans rr)
  subst s'
  exact ⟨d,ri,r,a,b,exactHead,heads,own,vri,vt,va⟩

theorem eligible_two_tests (s : Seat2) (a b : Test)
    (h : s.visits.map VisitReceipt.test = [a,b]) :
    eligible s.visits = true ↔ a ≠ .miss ∧ b ≠ .miss := by
  unfold eligible
  have em : (s.visits.any VisitReceipt.missed) = ([a,b].any (fun t => t == .miss)) := by
    rw [← h,List.any_map]
    rfl
  rw [em]
  simp

/-- The actual pair scanner preserves the independent ordinary matching
relation, checking both positions before outputs or election. -/
theorem paired_candidate_iff (f : Source2) (x y : InputSite) (i : Nat) :
    (∃ s,matchingSeat f [x,y] i = some s ∧ eligible s.visits = true) ↔
      PairMatch f x.shape y.shape i := by
  constructor
  · rintro ⟨s,e,ok⟩
    obtain ⟨d,ri,r,a,b,head,heads,_,_,fields,_⟩ := computed_seat_has_written_head e
    have both := (eligible_two_tests s _ _ fields).mp ok
    exact ⟨d,ri,r,a,b,visit a x.shape,visit b y.shape,head,heads,
      executable_visit_written a x.shape,executable_visit_written b y.shape,both.1,both.2⟩
  · rintro ⟨d,ri,r,a,b,u,v,head,heads,hu,hv,au,bv⟩
    obtain ⟨s,e,_,_,fields,_⟩ := paired_visits_for_written_head x y head heads
    rw [written_visit_exact hu,written_visit_exact hv] at fields
    exact ⟨s,e,(eligible_two_tests s u v fields).mpr ⟨au,bv⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
