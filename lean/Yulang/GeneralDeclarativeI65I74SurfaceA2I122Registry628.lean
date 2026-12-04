import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Goal628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

private def pickOne {A : Type} (xs : List A) : Option A :=
  match xs with | [x] => some x | _ => none

private theorem single_exact {A : Type} (xs : List A) (key : A → Nat)
    (sorted : xs.Pairwise (fun a b => key a < key b)) (a : A) :
    pickOne xs = some a ↔
    a ∈ xs ∧ ∀ b ∈ xs, key b = key a := by
  unfold pickOne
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

private def roleRow (f : Document) (n : String) (i : Nat) : Option (Nat × RoleDecl) :=
  match f.decls[i]? with
  | some (.role r) => if r.name == n then some (i,r) else none
  | _ => none

private theorem role_row {f : Document} {n : String} {i j : Nat} {r : RoleDecl} :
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

theorem role_lookup_iff (f : Document) (n : String) (i : Nat) (r : RoleDecl) :
    roleAt f n = some (i,r) ↔ WrittenRole f n i r := by
  let rs := (indices f).filterMap (roleRow f n)
  have read : roleAt f n = pickOne rs := by
    unfold roleAt pickOne rs roleRow
    split <;> split <;> simp_all <;> grind
  have sorted : rs.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap (roleRow f n)
    intro a b lt x hx y hy
    have e := (role_row.mp hx).1
    have q := (role_row.mp hy).1
    simpa [e,q] using lt
  have mem (j : Nat) (v : RoleDecl) : (j,v) ∈ rs ↔ f.decls[j]? = some (.role v) ∧ v.name = n := by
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

private def enumRow (f : Document) (n : String) (i : Nat) : Option (Nat × String) :=
  match f.decls[i]? with
  | some (.enum v t) => if n == v then some (i,t) else none
  | _ => none

private theorem enum_row {f : Document} {n t : String} {i j : Nat} :
    enumRow f n j = some (i,t) ↔ i = j ∧ f.decls[j]? = some (.enum n t) := by
  unfold enumRow
  cases h : f.decls[j]? with
  | none => simp
  | some d =>
    cases d <;> simp
    case enum v w =>
      by_cases hname : n = v
      · simp [hname,eq_comm]
      · simp [hname,Ne.symm hname]

theorem enum_lookup_iff (f : Document) (n t : String) (i : Nat) :
    enumAt f n = some (i,t) ↔ WrittenEnum f n t i := by
  let rs := (indices f).filterMap (enumRow f n)
  have read : enumAt f n = pickOne rs := by
    unfold enumAt pickOne rs enumRow
    split <;> split <;> simp_all <;> grind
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

private theorem list_head (h : Head) :
    (match h with | .listVar _ => true | _ => false) = true ↔ ∃ v, h = .listVar v := by
  cases h <;> simp

theorem scan_iff (f : Document) (n : Demand) (i : Nat) (s : Seat) :
    scan f n i = some s ↔ s.owner = i ∧ SeatWritten f n s := by
  constructor
  · intro h
    unfold scan at h
    cases pos : f.decls[i]? with
    | none => simp [pos] at h
    | some row =>
      cases row <;> simp only [pos,Option.bind_eq_bind,Option.bind_some] at h <;> try contradiction
      case implementation d =>
        cases n with
        | listMethod m =>
          obtain ⟨⟨k,r⟩,lookup,h⟩ := Option.bind_eq_some_iff.mp h
          by_cases hm : r.method = m
          · simp [hm,Option.pure_def] at h
            subst s
            exact ⟨rfl,d,pos,rfl,⟨k,r,(role_lookup_iff f d.role k r).mp lookup,hm⟩,list_head d.head⟩
          · simp [hm] at h
        | child r v =>
          by_cases hd : d.role = r
          · simp [hd,Option.pure_def] at h
            subst s
            exact ⟨rfl,d,pos,rfl,hd,by simp⟩
          · simp [hd] at h
  · rintro ⟨hs,d,hd,hv,hn⟩
    subst i
    unfold WrittenImpl at hd
    unfold scan
    simp only [hd,Option.bind_eq_bind,Option.bind_some]
    have hshape : (⟨s.owner,declOffset f s.owner,s.hit⟩ : Seat) = s := by cases s; simp_all
    cases n with
    | listMethod m =>
      obtain ⟨⟨k,r,hr,hm⟩,hit⟩ := hn
      rw [(role_lookup_iff f d.role k r).mpr hr]
      simp only [Option.bind_some,hm,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      cases hn : d.head with
      | named x =>
        have hh : s.hit = false := by cases sh : s.hit <;> simp_all
        simpa [hn,hh] using congrArg some hshape
      | listVar v =>
        have hh : s.hit = true := hit.mpr ⟨v,hn⟩
        simpa [hn,hh] using congrArg some hshape
    | child r v =>
      obtain ⟨hr,hit⟩ := hn
      simp only [hr,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      have e : (d.head == .named v) = s.hit := Bool.eq_iff_iff.mpr
        (beq_iff_eq.trans hit.symm)
      rw [e,hshape]

theorem tape_exact (f : Document) (n : Demand) : ExactTape f n (tape f n) := by
  unfold ExactTape tape
  constructor
  · apply List.pairwise_lt_range.filterMap (scan f n)
    intro i j lt a ha b hb
    have ai := ((scan_iff f n i a).mp ha).1
    have bj := ((scan_iff f n j b).mp hb).1
    simpa [ai,bj] using lt
  · intro s
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i,_,hi⟩
      exact ((scan_iff f n i s).mp hi).2
    · intro h
      have ⟨d,hd,_,_⟩ := h
      have bound := (List.getElem?_eq_some_iff.mp hd).choose
      exact ⟨s.owner,List.mem_range.mpr bound,(scan_iff f n s.owner s).mpr ⟨rfl,h⟩⟩

theorem selected_iff (f : Document) (n : Demand) (i : Nat) :
    selected (tape f n) = some i ↔ Chosen f n i := by
  let ts := tape f n
  have hx := tape_exact f n
  let positive := ts.filter Seat.hit
  have mem_pos (b : Seat) : b ∈ positive ↔ SeatWritten f n b ∧ b.hit = true := by
    rw [show positive = ts.filter Seat.hit from rfl,List.mem_filter,hx.2]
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
        refine ⟨⟨a,ah.1,owner,ah.2⟩,?_⟩
        intro b bh bt
        have bm := (mem_pos b).mpr ⟨bh,bt⟩
        rw [eq,List.mem_singleton] at bm
        simpa [bm] using owner
      | cons b t => rw [eq] at h; contradiction
  · rintro ⟨⟨a,ha,ai,ah⟩,hu⟩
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

theorem projection_scope_iff (f : Document) (i : Nat) :
    projectionsOnlyAt f i = true ↔ OnlyProjectionAt f i := by
  unfold projectionsOnlyAt OnlyProjectionAt
  constructor
  · intro h j d n a b hd hp
    have index := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hd).choose
    have res := List.all_eq_true.mp h j index
    unfold WrittenImpl at hd
    cases d with
    | mk role head scope assoc method =>
      change assoc = some (n,.listProj a b) at hp
      subst assoc
      simpa [hd] using res
  · intro h
    rw [List.all_eq_true]
    intro j _
    cases row : f.decls[j]? with
    | none => simp
    | some rowData =>
      cases rowData with
      | enum n t => simp
      | role d => simp
      | implementation d =>
        have only := h j d
        cases d with
        | mk role head scope assoc method =>
          cases assoc with
          | none => rfl
          | some r =>
            obtain ⟨n,r⟩ := r
            cases r with
            | named v => rfl
            | listProj a b => exact beq_iff_eq.mpr (only n a b row rfl)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
