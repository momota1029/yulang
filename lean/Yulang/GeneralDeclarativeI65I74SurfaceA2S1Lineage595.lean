import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Origin595

/-! The scoped tape exactly covers actual owner/site pairs. Its lexical
parent is itself a certified mark from the same original owner, not an
unrelated span with an identical spelling. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)

def Site.outer : Site → Option Site
  | .whereTail => some .whereClause
  | .whereArg => some .whereTail
  | .whereRhs => some .whereArg
  | .implRhs => some .implField
  | _ => none

def EnclosureListed (ps : List Part) (p : Part) : Prop :=
  match p.site.outer,p.enclosure with
  | none,none => True
  | some s,some (a,b) => ∃ q ∈ ps, q.site = s ∧ q.lead = a ∧ q.token = b
  | _,_ => False

theorem enclosure_listed_mono {ps qs : List Part} {p : Part}
    (sub : ∀ q ∈ ps, q ∈ qs) (hh : EnclosureListed ps p) : EnclosureListed qs p := by
  cases hs : p.site.outer with
  | none =>
    cases he : p.enclosure with
    | none => simp [EnclosureListed,hs,he]
    | some _ => simp [EnclosureListed,hs,he] at hh
  | some k =>
    cases he : p.enclosure with
    | none => simp [EnclosureListed,hs,he] at hh
    | some ab =>
      obtain ⟨a,b⟩ := ab
      simp only [EnclosureListed,hs,he] at hh ⊢
      obtain ⟨q,mem,rel⟩ := hh
      exact ⟨q,sub q mem,rel⟩

theorem where_enclosure_listed (d : Impl) (w : Where) (p : Part)
    (h : p ∈ partsOfWhere d w) : EnclosureListed (partsOfWhere d w) p := by
  simp only [partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h <;> subst p
  · trivial
  · refine ⟨(partsOfWhere d w)[0]'(by simp [partsOfWhere]),?_,rfl,rfl,rfl⟩
    exact List.getElem_mem _
  · refine ⟨(partsOfWhere d w)[1]'(by simp [partsOfWhere]),?_,rfl,rfl,rfl⟩
    exact List.getElem_mem _
  · refine ⟨(partsOfWhere d w)[2]'(by simp [partsOfWhere]),?_,rfl,rfl,rfl⟩
    exact List.getElem_mem _

theorem output_enclosure_listed (d : Impl) (o : Output) (p : Part)
    (h : p ∈ partsOfOutput d o) : EnclosureListed (partsOfOutput d o) p := by
  simp only [partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h <;> subst p
  · trivial
  · refine ⟨(partsOfOutput d o)[0]'(by simp [partsOfOutput]),?_,rfl,rfl,rfl⟩
    exact List.getElem_mem _

theorem part_enclosure_listed (s : Stmt) (p : Part)
    (h : p ∈ parts s) : EnclosureListed (parts s) p := by
  cases s with
  | role d =>
    cases ho : d.out with
    | none => simp [parts,ho] at h
    | some n =>
      simp only [parts,ho,List.mem_singleton] at h
      subst p
      trivial
  | impl d =>
    simp only [parts,List.mem_append] at h
    rcases h with h | h
    · cases hw : d.whereClause with
      | none => simp [hw] at h
      | some w =>
        simp only [hw] at h
        exact enclosure_listed_mono (fun q hm => by
          simp only [parts,hw,List.mem_append]
          exact Or.inl hm) (where_enclosure_listed d w p h)
    · cases ho : d.output with
      | none => simp [ho] at h
      | some o =>
        simp only [ho] at h
        exact enclosure_listed_mono (fun q hm => by
          simp only [parts,ho,List.mem_append]
          exact Or.inr hm) (output_enclosure_listed d o p h)
  | enum _ _ => simp [parts] at h
  | recursive _ => simp [parts] at h
  | call _ => simp [parts] at h

theorem parts_have_distinct_slots (s : Stmt) :
    ((parts s).map Part.site).Nodup := by
  cases s with
  | role d => cases h : d.out <;> simp [parts,h]
  | impl d =>
    cases hw : d.whereClause <;> cases ho : d.output <;>
      simp [parts,hw,ho,partsOfWhere,partsOfOutput]
  | enum _ _ => simp [parts]
  | recursive _ => simp [parts]
  | call _ => simp [parts]

theorem part_unique_at_site {s : Stmt} {p q : Part}
    (hp : p ∈ parts s) (hq : q ∈ parts s) (same : p.site = q.site) : p = q := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨il,_⟩ := List.getElem?_eq_some_iff.mp hi
  have lt : i < ((parts s).map Part.site).length := by simpa using il
  have hloc : ((parts s).map Part.site)[i]? = ((parts s).map Part.site)[j]? := by
    simp [hi,hj,same]
  have ij := (parts_have_distinct_slots s).eq_of_getElem?_eq lt hloc
  rw [ij] at hi
  exact Option.some.inj (hi.symm.trans hj)

theorem emit_origins_membership_iff (f : File) (m : Mark) :
    m ∈ emitOrigins f ↔ SourceOrigin f m := by
  simp only [emitOrigins,List.mem_flatMap,List.mem_map,SourceOrigin]
  constructor
  · rintro ⟨⟨row,i⟩,hit,part,mem,rfl⟩
    exact ⟨row,part,List.mk_mem_zipIdx_iff_getElem?.mp hit,mem,rfl⟩
  · rintro ⟨row,p,hit,mem,eq⟩
    refine ⟨(row,m.owner),List.mk_mem_zipIdx_iff_getElem?.mpr hit,p,mem,?_⟩
    exact eq.symm

theorem origins_unique_at_owner_and_site {f : File} {a b : Mark}
    (oa : SourceOrigin f a) (ob : SourceOrigin f b) (sameOwner : a.owner = b.owner)
    (sameSite : a.site = b.site) : a = b := by
  obtain ⟨ra,pa,la,ma,ea⟩ := oa
  obtain ⟨rb,pb,lb,mb,eb⟩ := ob
  rw [sameOwner] at la
  have rr : ra = rb := Option.some.inj (la.symm.trans lb)
  subst rb
  have sa : a.site = pa.site := congrArg Mark.site ea
  have sb : b.site = pb.site := congrArg Mark.site eb
  have pp : pa = pb := part_unique_at_site ma mb (sa.symm.trans (sameSite.trans sb))
  subst pb
  exact ea.trans ((congrArg (fun i => markOf i ra pa) sameOwner).trans eb.symm)

/-- Every non-top lexical ancestor is certified from the same original
row. The returned parent is itself valid against the full file bytes. -/
theorem exact_origin_has_parent {f : File} {m : Mark} {k : Site}
    (sc : SyntaxScope f) (h : SourceOrigin f m) (hk : m.site.outer = some k) :
    ∃ up, ExactOrigin f up ∧ up.owner = m.owner ∧ up.ownerKind = m.ownerKind ∧
      up.site = k ∧ up.span = m.enclosure := by
  obtain ⟨row,p,loc,pm,eq⟩ := h
  have hOut : p.site.outer = some k :=
    (congrArg (fun x => x.site.outer) eq).symm.trans hk
  have l := part_enclosure_listed row.value p pm
  unfold EnclosureListed at l
  cases hp : p.enclosure with
  | none => simp [hOut,hp] at l
  | some ab =>
    obtain ⟨a,b⟩ := ab
    rw [hOut,hp] at l
    obtain ⟨q,hm,hkq,ha,hb⟩ := l
    let up := markOf m.owner row q
    have src : SourceOrigin f up := ⟨row,q,loc,hm,rfl⟩
    refine ⟨up,⟨src,source_origin_reads_original_bytes sc src⟩,rfl,?_,hkq,?_⟩
    · have tags (s : Stmt) (x y : Part) (hx : x ∈ parts s) (hy : y ∈ parts s) :
          x.ownerKind = y.ownerKind := by
        cases s with
        | role d =>
          cases ho : d.out <;> simp [parts,ho] at hx hy
          rw [hx,hy]
        | impl d =>
          have fact (a : Part) (ha : a ∈ parts (.impl d)) : a.ownerKind = .implDecl := by
            simp only [parts,List.mem_append] at ha
            rcases ha with u | v
            · cases h : d.whereClause with
              | none => simp [h] at u
              | some w =>
                simp only [h,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at u
                rcases u with u | u | u | u <;> rw [u]
            · cases h : d.output with
              | none => simp [h] at v
              | some o =>
                simp only [h,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at v
                rcases v with v | v <;> rw [v]
          exact (fact x hx).trans (fact y hy).symm
        | enum _ _ => simp [parts] at hx
        | recursive _ => simp [parts] at hx
        | call _ => simp [parts] at hx
      change q.ownerKind = m.ownerKind
      exact (tags row.value q p hm pm).trans (congrArg Mark.ownerKind eq).symm
    · have he : (markOf m.owner row p).enclosure = m.enclosure :=
        (congrArg Mark.enclosure eq).symm
      apply Eq.trans _ he
      simp [up,markOf,ha,hb,hp]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1
