import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Registry629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem unique_iff_ordered_key {A K : Type} (xs : List A) (key : A → K)
    (rel : K → K → Prop) (irr : ∀ k, ¬ rel k k)
    (sorted : xs.Pairwise (fun a b => rel (key a) (key b))) (a : A) :
    unique xs = some a ↔ a ∈ xs ∧ ∀ b ∈ xs, key b = key a := by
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
      · rintro ⟨_,one⟩
        have h := (List.pairwise_cons.mp sorted).1 y (by simp)
        rw [one x (by simp),one y (by simp)] at h
        exact False.elim (irr _ h)

private def projectField (i j : Nat) (d : Impl629) : Option ProjectionAt :=
  match d.outputs[j]? with
  | some (o,Rhs629.project b m) => some ⟨i,j,o,b,m⟩
  | _ => none

private theorem project_field_iff (i j : Nat) (d : Impl629) (p : ProjectionAt) :
    projectField i j d = some p ↔ p.owner = i ∧ p.outputOrdinal = j ∧
      d.outputs[j]? = some (p.output,.project p.binder p.member) := by
  unfold projectField
  cases h : d.outputs[j]? with
  | none => simp
  | some slot =>
    obtain ⟨o,t⟩ := slot
    cases t with
    | ordinary rhs => simp
    | project b m => cases p; simp [eq_comm, and_left_comm, and_comm]

private def projectRow (f : Source) (i : Nat) : List ProjectionAt :=
  match f.decls[i]? with
  | some (.impl d) => (List.range d.outputs.length).filterMap (fun j => projectField i j d)
  | _ => []

private theorem project_row_mem (f : Source) (i : Nat) (p : ProjectionAt) :
    p ∈ projectRow f i ↔ p.owner = i ∧ ∃ d, f.decls[i]? = some (.impl d) ∧
      d.outputs[p.outputOrdinal]? = some (p.output,.project p.binder p.member) := by
  unfold projectRow
  cases h : f.decls[i]? with
  | none => simp
  | some d =>
    cases d
    case enum => simp
    case role => simp
    case impl d =>
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨j,_,hj⟩
        obtain ⟨o,ord,field⟩ := (project_field_iff i j d p).mp hj
        exact ⟨o,d,rfl,by simpa [ord] using field⟩
      · rintro ⟨o,s,hs,field⟩
        have eq : s = d := Decl629.impl.inj (Option.some.inj hs.symm)
        subst s
        exact ⟨p.outputOrdinal,List.mem_range.mpr (List.getElem?_eq_some_iff.mp field).choose,
          (project_field_iff i p.outputOrdinal d p).mpr ⟨o,rfl,field⟩⟩

private def projKey (p : ProjectionAt) : Nat × Nat := (p.owner,p.outputOrdinal)
private def lexNat (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem projection_lookup_iff (f : Source) (p : ProjectionAt) :
    projectionAt f = some p ↔ ProjectionWritten f p := by
  let ps := (indexed f).flatMap (projectRow f)
  have sort : ps.Pairwise (fun a b => lexNat (projKey a) (projKey b)) := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      unfold projectRow
      cases h : f.decls[i]? with
      | none => simp
      | some row =>
        cases row <;> try simp
        case impl d =>
          apply List.pairwise_lt_range.filterMap
          intro j k lt a ha b hb
          obtain ⟨a1,a2,_⟩ := (project_field_iff i j d a).mp ha
          obtain ⟨b1,b2,_⟩ := (project_field_iff i k d b).mp hb
          exact Or.inr ⟨a1.trans b1.symm,by simpa [projKey,a2,b2] using lt⟩
    · apply List.Pairwise.imp (R := (· < ·))
      · intro i j lt a ha b hb
        have ai := ((project_row_mem f i a).mp ha).1
        have bj := ((project_row_mem f j b).mp hb).1
        exact Or.inl (by simpa [projKey,ai,bj] using lt)
      · exact List.pairwise_lt_range
  have mem (q : ProjectionAt) : q ∈ ps ↔
      ∃ d, f.decls[q.owner]? = some (.impl d) ∧
        d.outputs[q.outputOrdinal]? = some (q.output,.project q.binder q.member) := by
    change _ ∈ List.flatMap _ _ ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i,_,mi⟩
      obtain ⟨a,d,de,h⟩ := (project_row_mem f i q).mp mi
      exact ⟨d,by simpa [a] using de,h⟩
    · rintro ⟨d,hd,qh⟩
      exact ⟨q.owner,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hd).choose,
        (project_row_mem f _ _).mpr ⟨rfl,d,hd,qh⟩⟩
  change unique ps = _ ↔ _
  rw [unique_iff_ordered_key ps projKey lexNat (by intro k; simp [lexNat]) sort]
  constructor
  · rintro ⟨h,all⟩
    refine ⟨(mem p).mp h,?_⟩
    intro i j d o b m hd hp
    have eq := all ⟨i,j,o,b,m⟩ ((mem _).mpr ⟨d,hd,hp⟩)
    exact Prod.mk.inj eq
  · rintro ⟨h,all⟩
    refine ⟨(mem p).mpr h,?_⟩
    intro q qm
    obtain ⟨d,hd,hp⟩ := (mem q).mp qm
    obtain ⟨ei,ej⟩ := all _ _ _ _ _ _ hd hp
    simp [projKey,ei,ej]

private def holderField (f : Source) (p : ProjectionAt) (d : Impl629) (k : Nat) :
    Option (Nat × Scope × Nat) := do
  let w ← d.scopes[k]?
  let (ri,r) ← getRole f w.role
  if w.binder != p.binder || (getMember r p.member).isNone then none else some (k,w,ri)

private theorem holder_field_iff (f : Source) (p : ProjectionAt) (d : Impl629)
    (i k : Nat) (w : Scope) (ri : Nat) :
    holderField f p d i = some (k,w,ri) ↔ k = i ∧ HolderWritten f p d k w ri := by
  constructor
  · intro h
    unfold holderField at h
    obtain ⟨v,scope,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j,r⟩,role,h⟩ := Option.bind_eq_some_iff.mp h
    by_cases bound : v.binder = p.binder
    · cases memb : getMember r p.member with
      | none => simp [bound,memb] at h
      | some kv =>
        obtain ⟨a,b⟩ := kv
        simp only [bound,memb,bne_self_eq_false,Option.isNone_some,Bool.or_self,
          Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨rfl,scope,bound,r,a,b,(role_lookup_iff f v.role j r).mp role,
          (member_lookup_iff r p.member a b).mp memb⟩
    · simp [bound] at h
  · rintro ⟨rfl,s,b,r,j,df,rw,mw⟩
    have eqR := (role_lookup_iff f w.role ri r).mpr rw
    have eqM := (member_lookup_iff r p.member j df).mpr mw
    simp [holderField,s,eqR,eqM,b]

private theorem unique_holder_iff (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) :
    unique ((List.range d.scopes.length).filterMap (holderField f p d)) = some (k,w,ri) ↔
    HolderWritten f p d k w ri ∧ ∀ j u r, HolderWritten f p d j u r → j = k := by
  let hs := (List.range d.scopes.length).filterMap (holderField f p d)
  have key : hs.Pairwise (fun (a b : Nat × Scope × Nat) => a.1 < b.1) := by
    apply List.pairwise_lt_range.filterMap
    rintro a b lt ⟨ak,aw,ar⟩ ha ⟨bk,bw,br⟩ hb
    have aa := ((holder_field_iff f p d a ak aw ar).mp ha).1
    have bb := ((holder_field_iff f p d b bk bw br).mp hb).1
    simpa [aa,bb] using lt
  have mem (i : Nat) (v : Scope) (j : Nat) :
      (i,v,j) ∈ hs ↔ HolderWritten f p d i v j := by
    unfold hs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨l,_,h⟩
      exact ((holder_field_iff f p d l i v j).mp h).2
    · intro h
      exact ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.1).choose,
        (holder_field_iff f p d i i v j).mpr ⟨rfl,h⟩⟩
  change unique hs = _ ↔ _
  rw [unique_iff_ordered_key hs Prod.fst (· < ·) Nat.lt_irrefl key]
  constructor
  · rintro ⟨hm,un⟩
    exact ⟨(mem k w ri).mp hm,fun j v r h => un (j,v,r) ((mem j v r).mpr h)⟩
  · rintro ⟨hm,un⟩
    refine ⟨(mem k w ri).mpr hm,?_⟩
    rintro ⟨j,v,r⟩ h
    exact un j v r ((mem j v r).mp h)

private theorem named_member_iff (w : Scope) (m : String) :
    w.named.elim true (fun s => s.1 == m) = true ↔
    w.named = none ∨ ∃ e,w.named = some (m,e) := by
  cases h : w.named with
  | none => simp
  | some s => obtain ⟨n,r⟩ := s; simp

private def reservedShape (f : Source) (p : ProjectionAt) (d : Impl629) (k : Nat)
    (w : Scope) (ri : Nat) : Reservation :=
  ⟨p,rhsSite f p.owner d p.outputOrdinal p.output (.project p.binder p.member),
    ri,k,scopeSite f p.owner d k w,w.role,gen f.size p.owner,projOut f.size p.owner,
    ⟨w.binder,w.role,k,p.member,gen f.size p.owner⟩⟩

private theorem reservation_shape (f : Source) (p : ProjectionAt) (d : Impl629)
    (k : Nat) (w : Scope) (ri : Nat) (q : Reservation) :
    reservedShape f p d k w ri = q ↔ ReservationExact f p d k w ri q := by
  cases q
  simp only [reservedShape,ReservationExact,Reservation.mk.injEq,gen,projOut]
  constructor <;> rintro ⟨a,b,c,d,e,g,h,i,j⟩ <;>
    exact ⟨a.symm,b.symm,c.symm,d.symm,e.symm,g.symm,h.symm,i.symm,j.symm⟩

theorem reservation_iff (f : Source) (p : ProjectionAt) (d : Impl629) (q : Reservation) :
    reserve f p d = some q ↔ ReservationWritten f p d q := by
  constructor
  · intro h
    unfold reserve at h
    cases hd : d.head with
    | named n => simp [hd] at h
    | listVar a =>
      by_cases he : p.binder = a
      · subst a
        simp only [hd,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
        change ((unique ((List.range d.scopes.length).filterMap (holderField f p d))).bind
          (fun (k,w,ri) => if !w.named.elim true (fun s => s.1 == p.member)
            then none else some (reservedShape f p d k w ri))) = some q at h
        obtain ⟨⟨k,w,ri⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
        have holder := (unique_holder_iff f p d k w ri).mp read
        cases hm : w.named.elim true (fun s => s.1 == p.member) with
        | false => simp [hm] at h
        | true =>
          have qeq : reservedShape f p d k w ri = q := by simpa [hm] using h
          exact ⟨hd,k,w,ri,holder.1,holder.2,
            (named_member_iff w p.member).mp hm,(reservation_shape f p d k w ri q).mp qeq⟩
      · simp [hd,he] at h
  · rintro ⟨hd,k,w,ri,hw,single,named,eq⟩
    have hu := (unique_holder_iff f p d k w ri).mpr ⟨hw,single⟩
    have hm := (named_member_iff w p.member).mpr named
    have er := (reservation_shape f p d k w ri q).mpr eq
    unfold reserve
    simp only [hd,bne_self_eq_false,Bool.false_eq_true,ite_false]
    change ((unique ((List.range d.scopes.length).filterMap (holderField f p d))).bind
      (fun (k,w,ri) => if !w.named.elim true (fun s => s.1 == p.member)
        then none else some (reservedShape f p d k w ri))) = some q
    simp [hu,hm,er]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
