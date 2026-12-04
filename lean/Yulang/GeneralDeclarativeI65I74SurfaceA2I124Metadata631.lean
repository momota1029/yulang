import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Producer631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
set_option linter.unusedSimpArgs false

theorem rawRoleUnique {f : Source} {name : String} {i j : Nat} {r s : Role629}
    (a : RoleWritten f name i r) (b : RoleWritten f name j s) : j = i ∧ s = r := by
  have h := a.2.2 j s b.1 b.2.1
  subst j
  exact ⟨rfl,Decl629.role.inj (Option.some.inj (b.1.symm.trans a.1))⟩

def AdmittedAt (f : Source) (p : ProjectionAt) (i : Nat) : Prop :=
  ∃ d ri r, f.decls[i]? = some (.impl d) ∧ RoleWritten f d.role ri r ∧
    RawBody r d ∧ (RawSafe f d r ∨ RawReached f p i d r)

theorem old_demand_is_admitted {f : Source} {p : ProjectionAt} {s : Seat} {v : Inspection}
    (h : DemandWritten f p s v) : AdmittedAt f p s.owner := by
  obtain ⟨d,ri,r,a,decl,head,role,body,shape⟩ := h
  refine ⟨d,ri,r,decl,role,(body_from_bytes_iff f _ _ _ _).mpr ⟨v.body,body⟩,?_⟩
  rcases shape with ⟨sc,outs,types,_,_⟩ | ⟨w,q,sc,bind,outs,types,owner,ord,rs,_,_⟩
  · exact Or.inl ⟨sc,Or.inl ⟨outs,types⟩⟩
  · obtain ⟨k,u,hri,hk,_,_⟩ := reservation_recovers_holder rs
    have hw : d.scopes[k]? = some u := hk.2.1.1
    rw [sc] at hw
    cases k with
    | zero =>
      have eq : u = w := Option.some.inj (by simpa using hw.symm)
      subst u
      exact Or.inr ⟨owner,ord,outs,types,w,hri,sc,by
        have hh : a = p.binder := Head.listVar.inj (head.symm.trans hk.1)
        exact bind.trans hh,hk⟩
    | succ n => simp at hw

theorem written_safe_plain_builds_old {f : Source} {p : ProjectionAt} {s : Seat}
    {d : Impl629} {ri : Nat} {r : Role629} {a : String}
    (decl : f.decls[s.owner]? = some (.impl d)) (head : d.head = .listVar a)
    (role : RoleWritten f d.role ri r) (body : RawBody r d)
    (sc : d.scopes = []) (out : d.outputs = []) (types : r.types = []) :
    ∃ v,DemandWritten f p s v := by
  obtain ⟨b,bw⟩ := (body_from_bytes_iff f s.owner ri r d).mp body
  exact ⟨⟨[writtenRoot f s.owner d],b,none⟩,d,ri,r,a,decl,head,role,bw,
    Or.inl ⟨sc,out,types,rfl,rfl⟩⟩

theorem written_reached_builds_old {f : Source} {p : ProjectionAt} {s : Seat}
    {d : Impl629} {ri : Nat} {r : Role629}
    (decl : f.decls[s.owner]? = some (.impl d))
    (role : RoleWritten f d.role ri r) (body : RawBody r d)
    (shape : RawReached f p s.owner d r) :
    ∃ v,DemandWritten f p s v := by
  obtain ⟨owner,ord,outs,types,w,rj,sc,bind,holder⟩ := shape
  obtain ⟨b,bw⟩ := (body_from_bytes_iff f s.owner ri r d).mp body
  let q := reserveFromHolder f p d 0 w rj
  let v : Inspection := ⟨[writtenRoot f s.owner d,
    writtenItem f s.owner q.whereOrdinal q.whereSite q.whereRole],b,some q⟩
  exact ⟨v,d,ri,r,p.binder,decl,holder.1,role,bw,Or.inr
    ⟨w,q,sc,bind,outs,types,owner,ord,holder_builds_reservation holder,rfl,rfl⟩⟩

theorem admitted_metadata_some {f : Source} {p : ProjectionAt} {s : Seat} {round : Nat}
    (hit : HeadHit f (.root f.consumer.method) s.owner) (h : AdmittedAt f p s.owner) :
    ∃ v,inspectMetadata f p (exactGraph f round) s = some v := by
  obtain ⟨d,ri,r,decl,role,body,shape⟩ := h
  obtain ⟨d',hd,_,_,a,_,_,head⟩ := hit
  have eq := Decl629.impl.inj (Option.some.inj (hd.symm.trans decl))
  subst d'
  have rr := (role_lookup_iff f d.role ri r).mpr role
  rcases shape with ⟨sc,⟨out,ty⟩ | ⟨n,k,out,len,ty⟩⟩ | reached
  · obtain ⟨v,hv⟩ := written_safe_plain_builds_old decl head role body sc out ty
    have run := (demand_read_iff f p s v round).mpr hv
    exact ⟨v,by simpa [inspectMetadata,decl,rr,sc,out] using run⟩
  · obtain ⟨t,ht,_⟩ := (type_from_bytes_iff f s.owner ri r d n k).mp ty
    obtain ⟨b,hb⟩ := (body_from_bytes_iff f s.owner ri r d).mp body
    have tr := (effective_type_iff f s.owner ri r d n t).mpr ht
    have br := (effective_body_iff f s.owner ri r d b).mpr hb
    exact ⟨⟨[writtenRoot f s.owner d],b,none⟩,
      by simp [inspectMetadata,decl,rr,sc,out,len,tr,br]⟩
  · obtain ⟨v,hv⟩ := written_reached_builds_old decl role body reached
    have run := (demand_read_iff f p s v round).mpr hv
    have sc := reached.2.2.2.2
    obtain ⟨w,j,hw,_,_⟩ := sc
    exact ⟨v,by simpa [inspectMetadata,decl,rr,hw] using run⟩

theorem metadata_some_admitted {f : Source} {p : ProjectionAt} {s : Seat} {v : Inspection}
    {round : Nat} (hit : HeadHit f (.root f.consumer.method) s.owner)
    (h : inspectMetadata f p (exactGraph f round) s = some v) : AdmittedAt f p s.owner := by
  obtain ⟨d,decl,ri,r,a,role,method,head⟩ := hit
  have rr := (role_lookup_iff f d.role ri r).mpr role
  simp [inspectMetadata,decl,rr] at h
  split at h
  · rename_i n a' sc out
    by_cases len : r.types.length = 1
    · simp only [len,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
      obtain ⟨ty,ht,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,_⟩ := Option.bind_eq_some_iff.mp h
      have bt := (effective_body_iff f s.owner ri r d b).mp hb
      have tt := (effective_type_iff f s.owner ri r d n ty).mp ht
      have rawbody := (body_from_bytes_iff f _ _ _ _).mpr ⟨b,bt⟩
      have rawtype := (type_from_bytes_iff f s.owner ri r d n ty.nominal).mpr ⟨ty,tt,rfl⟩
      have hnom : ty.nominal = a' := by
        obtain ⟨⟨_,_,_,_,⟨ho,_⟩ | ⟨ho,_⟩⟩,_⟩ := tt
        · rw [out] at ho
          simpa using ho.symm
        · simp [out] at ho
      rw [hnom] at rawtype
      exact ⟨d,ri,r,decl,role,rawbody,Or.inl ⟨sc,Or.inr ⟨n,a',out,len,rawtype⟩⟩⟩
    · simp [len] at h
  · exact old_demand_is_admitted ((demand_read_iff f p s v round).mp h)

theorem metadata_some_iff {f : Source} {p : ProjectionAt} {s : Seat} {round : Nat}
    (hit : HeadHit f (.root f.consumer.method) s.owner) :
    (∃ v,inspectMetadata f p (exactGraph f round) s = some v) ↔ AdmittedAt f p s.owner :=
  ⟨fun ⟨_,h⟩ => metadata_some_admitted hit h,admitted_metadata_some hit⟩


/-- A safe hit carries no reservation, including the new ordinary-output shape. -/
theorem safe_metadata {f : Source} {p : ProjectionAt} {s : Seat} {round : Nat}
    {d : Impl629} {ri : Nat} {r : Role629} {a : String}
    (decl : f.decls[s.owner]? = some (.impl d)) (head : d.head = .listVar a)
    (role : RoleWritten f d.role ri r) (body : RawBody r d) (shape : RawSafe f d r) :
    ∃ v,inspectMetadata f p (exactGraph f round) s = some v ∧ v.reservation = none := by
  have rr := (role_lookup_iff f d.role ri r).mpr role
  obtain ⟨b,hb⟩ := (body_from_bytes_iff f s.owner ri r d).mp body
  have br := (effective_body_iff f s.owner ri r d b).mpr hb
  refine ⟨⟨[writtenRoot f s.owner d],b,none⟩,?_,rfl⟩
  rcases shape with ⟨sc,⟨out,ty⟩ | ⟨n,k,out,len,ty⟩⟩
  · simp [inspectMetadata,inspect,decl,rr,head,sc,out,ty,br,writtenRoot]
  · obtain ⟨t,ht,_⟩ := (type_from_bytes_iff f s.owner ri r d n k).mp ty
    have tr := (effective_type_iff f s.owner ri r d n t).mpr ht
    simp [inspectMetadata,decl,rr,sc,out,len,tr,br]

/-- The one written reached projection produces its reservation only
after the independent input decision. -/
theorem reached_metadata {f : Source} {p : ProjectionAt} {s : Seat} {round : Nat}
    {d : Impl629} {ri : Nat} {r : Role629}
    (decl : f.decls[s.owner]? = some (.impl d))
    (role : RoleWritten f d.role ri r) (body : RawBody r d)
    (shape : RawReached f p s.owner d r) :
    ∃ v q,inspectMetadata f p (exactGraph f round) s = some v ∧
      v.reservation = some q ∧ q.site = p := by
  obtain ⟨owner,ord,outs,types,w,rj,sc,bind,holder⟩ := shape
  obtain ⟨b,bw⟩ := (body_from_bytes_iff f s.owner ri r d).mp body
  let q := reserveFromHolder f p d 0 w rj
  let v : Inspection := ⟨[writtenRoot f s.owner d,
    writtenItem f s.owner q.whereOrdinal q.whereSite q.whereRole],b,some q⟩
  have old : DemandWritten f p s v := ⟨d,ri,r,p.binder,decl,holder.1,role,bw,Or.inr
    ⟨w,q,sc,bind,outs,types,owner,ord,holder_builds_reservation holder,rfl,rfl⟩⟩
  have rv := (demand_read_iff f p s v round).mpr old
  have rr := (role_lookup_iff f d.role ri r).mpr role
  exact ⟨v,q,by simpa [inspectMetadata,decl,rr,sc] using rv,rfl,rfl⟩

theorem safe_ne_reached {f : Source} {p : ProjectionAt} {i : Nat} {d : Impl629}
    {r : Role629} (decl : f.decls[i]? = some (.impl d)) (safe : RawSafe f d r) :
    ¬ Reaches f p i := by
  rintro ⟨_,d',_,r',decl',_,reach⟩
  have eq := Decl629.impl.inj (Option.some.inj (decl'.symm.trans decl))
  subst d'
  obtain ⟨_,_,_,_,w,_,sc,_,_⟩ := reach
  rw [safe.1] at sc
  contradiction

/-- Input slope and metadata agreement are conclusions per head, not a
matched or ordered inspection list supplied on the source side. -/
theorem metadata_classifies_reservation {f : Source} {p : ProjectionAt} {s : Seat}
    {round : Nat} {v : Inspection}
    (hit : HeadHit f (.root f.consumer.method) s.owner)
    (h : AdmittedAt f p s.owner)
    (ev : inspectMetadata f p (exactGraph f round) s = some v) :
    (v.reservation = none ↔ ¬ Reaches f p s.owner) ∧
      (∀ q,v.reservation = some q → q.site.owner = s.owner) := by
  obtain ⟨d,ri,r,decl,role,body,shape⟩ := h
  rcases shape with safe | reach
  · obtain ⟨d',hd,_,_,a,_,_,head⟩ := hit
    have eq := Decl629.impl.inj (Option.some.inj (hd.symm.trans decl))
    subst d'
    obtain ⟨v',run,rv⟩ := safe_metadata (p := p) (round := round) decl head role body safe
    have eql := Option.some.inj (ev.symm.trans run)
    subst v'
    exact ⟨⟨fun _ => safe_ne_reached decl safe,fun _ => rv⟩,fun q hq => by rw [rv] at hq; contradiction⟩
  · obtain ⟨v',q,run,res,qp⟩ :=
      reached_metadata (p := p) (round := round) decl role body reach
    have eql := Option.some.inj (ev.symm.trans run)
    subst v'
    have actual : Reaches f p s.owner := ⟨hit,d,ri,r,decl,role,reach⟩
    refine ⟨⟨fun hn => by rw [res] at hn; contradiction,fun bad => False.elim (bad actual)⟩,?_⟩
    intro q' rq
    have eq := Option.some.inj (rq.symm.trans res)
    subst q'
    exact (congrArg ProjectionAt.owner qp).trans reach.1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
