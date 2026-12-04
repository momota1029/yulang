import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Goal629

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

private theorem single_exact {A : Type} (xs : List A) (key : A → Nat)
    (sorted : xs.Pairwise (fun a b => key a < key b)) (a : A) :
    unique xs = some a ↔
    a ∈ xs ∧ ∀ b ∈ xs, key b = key a := by
  unfold unique
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [Option.some.injEq,List.mem_singleton,forall_eq]
      exact ⟨fun h => ⟨h.symm,congrArg key h⟩,fun h => h.1.symm⟩
    | cons y ys =>
      constructor
      · intro h; contradiction
      · rintro ⟨_,uniq⟩
        have h := (List.pairwise_cons.mp sorted).1 y (by simp)
        have p := uniq x (by simp)
        have q := uniq y (by simp)
        omega

private def roleRow (f : Source) (n : String) (i : Nat) : Option (Nat × Role629) :=
  match f.decls[i]? with
  | some (.role r) => if r.name == n then some (i,r) else none
  | _ => none

private theorem role_row {f : Source} {n : String} {i j : Nat} {r : Role629} :
    roleRow f n j = some (i,r) ↔ i = j ∧ f.decls[j]? = some (.role r) ∧ r.name = n := by
  unfold roleRow
  cases h : f.decls[j]? with
  | none => simp
  | some d =>
    cases d <;> simp
    case role v =>
      by_cases hname : v.name = n
      · constructor
        · rintro ⟨_,rfl,rfl⟩
          exact ⟨rfl,rfl,hname⟩
        · rintro ⟨rfl,rfl,_⟩
          exact ⟨hname,rfl,rfl⟩
      · constructor
        · rintro ⟨x,_,_⟩
          exact False.elim (hname x)
        · rintro ⟨_,rfl,x⟩
          exact False.elim (hname x)

theorem role_lookup_iff (f : Source) (n : String) (i : Nat) (r : Role629) :
    getRole f n = some (i,r) ↔ RoleWritten f n i r := by
  let rs := (indexed f).filterMap (roleRow f n)
  have read : getRole f n = unique rs := rfl
  have sorted : rs.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap (roleRow f n)
    intro a b lt x hx y hy
    have e := (role_row.mp hx).1
    have q := (role_row.mp hy).1
    simpa [e,q] using lt
  have mem (j : Nat) (v : Role629) : (j,v) ∈ rs ↔ f.decls[j]? = some (.role v) ∧ v.name = n := by
    unfold rs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨k,_,h⟩
      obtain ⟨rfl,x,y⟩ := role_row.mp h
      exact ⟨x,y⟩
    · rintro ⟨h,g⟩
      have bound := (List.getElem?_eq_some_iff.mp h).choose
      exact ⟨j,List.mem_range.mpr bound,role_row.mpr ⟨rfl,h,g⟩⟩
  rw [read,single_exact rs Prod.fst sorted]
  constructor
  · rintro ⟨m,un⟩
    obtain ⟨h,q⟩ := (mem i r).mp m
    exact ⟨h,q,fun j v h n => un (j,v) ((mem j v).mpr ⟨h,n⟩)⟩
  · rintro ⟨h,n,un⟩
    refine ⟨(mem i r).mpr ⟨h,n⟩,?_⟩
    rintro ⟨j,v⟩ m
    exact un j v ((mem j v).mp m).1 ((mem j v).mp m).2

private def enumRow (f : Source) (n : String) (i : Nat) : Option (Nat × String) :=
  match f.decls[i]? with
  | some (.enum v t) => if v == n then some (i,t) else none
  | _ => none

private theorem enum_row {f : Source} {n t : String} {i j : Nat} :
    enumRow f n j = some (i,t) ↔ i = j ∧ f.decls[j]? = some (.enum n t) := by
  unfold enumRow
  cases h : f.decls[j]? with
  | none => simp
  | some d =>
    cases d <;> simp
    case enum v w =>
      by_cases hname : n = v
      · simp [hname,eq_comm]
      · simp [Ne.symm hname]

theorem enum_lookup_iff (f : Source) (n t : String) (i : Nat) :
    getEnum f n = some (i,t) ↔ EnumWritten f n t i := by
  let rs := (indexed f).filterMap (enumRow f n)
  have read : getEnum f n = unique rs := rfl
  have sorted : rs.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap (enumRow f n)
    intro a b lt x hx y hy
    have e := (enum_row.mp hx).1
    have q := (enum_row.mp hy).1
    simpa [e,q] using lt
  have mem (j : Nat) (v : String) : (j,v) ∈ rs ↔ f.decls[j]? = some (.enum n v) := by
    unfold rs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨k,_,h⟩
      obtain ⟨rfl,x⟩ := enum_row.mp h
      exact x
    · intro h
      have bound := (List.getElem?_eq_some_iff.mp h).choose
      exact ⟨j,List.mem_range.mpr bound,enum_row.mpr ⟨rfl,h⟩⟩
  rw [read,single_exact rs Prod.fst sorted]
  constructor
  · rintro ⟨m,un⟩
    exact ⟨(mem i t).mp m,fun j v h => un (j,v) ((mem j v).mpr h)⟩
  · rintro ⟨h,un⟩
    refine ⟨(mem i t).mpr h,?_⟩
    rintro ⟨j,v⟩ m
    exact un j v ((mem j v).mp m)

private def memberRow (r : Role629) (n : String) (i : Nat) : Option (Nat × Option String) := do
  let (m,a) ← r.types[i]?
  if n == m then some (i,a) else none

private theorem member_row (r : Role629) (n : String) (i j : Nat) (v : Option String) :
    memberRow r n j = some (i,v) ↔ i = j ∧ r.types[j]? = some (n,v) := by
  unfold memberRow
  cases h : r.types[j]? with
  | none => simp
  | some p =>
    obtain ⟨m,a⟩ := p
    by_cases nm : n = m
    · subst m
      simp only [Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,ite_true,
        Option.some.injEq,Prod.mk.injEq,true_and]
      exact ⟨fun ⟨hi,ha⟩ => ⟨hi.symm,ha⟩,fun ⟨hi,ha⟩ => ⟨hi.symm,ha⟩⟩
    · simp only [Option.bind_eq_bind,Option.bind_some,beq_iff_eq,nm,ite_false,
        reduceCtorEq,Option.some.injEq,Prod.mk.injEq,Ne.symm nm,false_and,and_false]

theorem member_lookup_iff (r : Role629) (n : String) (i : Nat) (v : Option String) :
    getMember r n = some (i,v) ↔ MemberWritten r n i v := by
  let rs := (List.range r.types.length).filterMap (memberRow r n)
  have sorted : rs.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap
    intro a b lt x hx y hy
    have e := ((member_row r n x.1 a x.2).mp hx).1
    have q := ((member_row r n y.1 b y.2).mp hy).1
    simpa [e,q] using lt
  have mem (j : Nat) (a : Option String) : (j,a) ∈ rs ↔ r.types[j]? = some (n,a) := by
    unfold rs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨k,_,hk⟩
      obtain ⟨rfl,h⟩ := (member_row r n j k a).mp hk
      exact h
    · intro h
      exact ⟨j,List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).choose,
        (member_row r n j j a).mpr ⟨rfl,h⟩⟩
  change unique rs = _ ↔ _
  rw [single_exact rs Prod.fst sorted]
  constructor
  · rintro ⟨m,one⟩
    exact ⟨(mem i v).mp m,fun j a h => one (j,a) ((mem j a).mpr h)⟩
  · rintro ⟨h,one⟩
    refine ⟨(mem i v).mpr h,?_⟩
    rintro ⟨j,a⟩ m
    exact one j a ((mem j a).mp m)

theorem list_head (h : Head) :
    (match h with | .listVar _ => true | _ => false) = true ↔ HeadAt h := by
  cases h <;> simp [HeadAt]

theorem scan_iff (f : Source) (n : Request) (i : Nat) (s : Seat) :
    scan f n i = some s ↔ s.owner = i ∧ SeatWritten f n s := by
  constructor
  · intro h
    unfold scan at h
    cases pos : f.decls[i]? with
    | none => simp [pos] at h
    | some row =>
      cases row <;> simp only [pos,Option.bind_eq_bind,Option.bind_some] at h <;> try contradiction
      case impl d =>
        cases n with
        | root m =>
          obtain ⟨⟨k,r⟩,lookup,h⟩ := Option.bind_eq_some_iff.mp h
          by_cases hm : r.method = m
          · simp [hm,Option.pure_def] at h
            subst s
            exact ⟨rfl,rfl,d,pos,⟨k,r,(role_lookup_iff f d.role k r).mp lookup,hm⟩,list_head d.head⟩
          · simp [hm] at h
        | child r v =>
          by_cases hd : d.role = r
          · simp [hd,Option.pure_def] at h
            subst s
            exact ⟨rfl,rfl,d,pos,hd,by simp⟩
          · simp [hd] at h
  · rintro ⟨hs,hv,d,hd,hn⟩
    subst i
    unfold scan
    simp only [hd,Option.bind_eq_bind,Option.bind_some]
    have shape : (⟨s.owner,rowAt f s.owner,s.hit⟩ : Seat) = s := by cases s; simp_all
    cases n with
    | root m =>
      obtain ⟨⟨k,r,hr,hm⟩,hit⟩ := hn
      rw [(role_lookup_iff f d.role k r).mpr hr]
      simp only [Option.bind_some,hm,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      have e : (match d.head with | .listVar _ => true | _ => false) = s.hit :=
        Bool.eq_iff_iff.mpr ((list_head d.head).trans hit.symm)
      cases hh : d.head <;> rw [hh] at e <;> simp only at e
      all_goals first | change some (⟨s.owner,rowAt f s.owner,false⟩ : Seat) = some s | change some (⟨s.owner,rowAt f s.owner,true⟩ : Seat) = some s
      all_goals rw [e,shape]
    | child r v =>
      obtain ⟨hr,hit⟩ := hn
      simp only [hr,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      have e : (d.head == .named v) = s.hit :=
        Bool.eq_iff_iff.mpr (beq_iff_eq.trans hit.symm)
      rw [e,shape]

theorem tape_exact (f : Source) (n : Request) : TapeWritten f n (tape f n) := by
  unfold TapeWritten tape
  constructor
  · apply List.pairwise_lt_range.filterMap (scan f n)
    intro i j lt a ha b hb
    have ai := ((scan_iff f n i a).mp ha).1
    have bj := ((scan_iff f n j b).mp hb).1
    simpa [ai,bj] using lt
  · constructor
    · intro s hs
      obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hs
      exact ((scan_iff f n i s).mp hi).2
    · intro s h
      have original := h
      obtain ⟨_,d,hd,_⟩ := h
      have bound := (List.getElem?_eq_some_iff.mp hd).choose
      exact List.mem_filterMap.mpr
        ⟨s.owner,List.mem_range.mpr bound,(scan_iff f n s.owner s).mpr ⟨rfl,original⟩⟩

theorem selected_iff (f : Source) (n : Request) (i : Nat) :
    selected (tape f n) = some i ↔ Wins f n i := by
  let ts := tape f n
  have hx := tape_exact f n
  let positive := ts.filter Seat.hit
  have mem_pos (b : Seat) : b ∈ positive ↔ SeatWritten f n b ∧ b.hit = true := by
    rw [show positive = ts.filter Seat.hit from rfl,List.mem_filter]
    exact and_congr
      ⟨fun h => hx.2.1 b h,fun h => hx.2.2 b h⟩ Iff.rfl
  have pair : positive.Pairwise (fun a b => a.owner < b.owner) := hx.1.filter _
  change ((match positive with | [b] => some b.owner | _ => none) = some i) ↔ _
  constructor
  · intro h
    cases eq : positive with
    | nil => rw [eq] at h; contradiction
    | cons a tl =>
      cases tl with
      | nil =>
        have owner : a.owner = i := by simpa [eq] using h
        have ah := (mem_pos a).mp (by simp [eq])
        refine ⟨⟨a,ah.1,ah.2,owner⟩,?_⟩
        intro b bh bt
        have bm := (mem_pos b).mpr ⟨bh,bt⟩
        rw [eq,List.mem_singleton] at bm
        simpa [bm] using owner
      | cons b t => rw [eq] at h; contradiction
  · rintro ⟨⟨a,ha,ah,ai⟩,hu⟩
    have am := (mem_pos a).mpr ⟨ha,ah⟩
    cases eq : positive with
    | nil => simp [eq] at am
    | cons b tl =>
      cases tl with
      | nil =>
        have ba : a = b := by simpa [eq] using am
        simpa [eq,ba] using ai
      | cons c etc =>
        rw [eq] at pair
        have bb := (mem_pos b).mp (by simp [eq])
        have cc := (mem_pos c).mp (by simp [eq])
        have lt := (List.pairwise_cons.mp pair).1 c (by simp)
        rw [hu b bb.1 bb.2,hu c cc.1 cc.2] at lt
        exact (Nat.lt_irrefl i lt).elim

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
