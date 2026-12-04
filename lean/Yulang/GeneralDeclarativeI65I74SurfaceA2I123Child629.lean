import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Defaults629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem authored_child_replays {f : Source} {seed : String} {w : Scope} {x : LeafOrigin}
    (h : LeafWritten f seed w x) :
    ∃ b, groundChild f seed w = some b ∧ ExactChild f seed w x b := by
  obtain ⟨slot,wins,row,role,scope,types,ty,body⟩ := h
  have elected := (selected_iff f (.child w.role seed) x.row).mpr wins
  have roleAt := (role_lookup_iff f w.role x.holder x.role).mpr role
  have assoc := (effective_type_iff f x.row x.holder x.role x.impl x.slot x.ty).mpr ty
  have method := (effective_body_iff f x.row x.holder x.role x.impl x.body).mpr body
  refine ⟨⟨x.row,x.holder,tape f (.child w.role seed),x.slot,x.ty,x.body⟩,?_,
    rfl,rfl,tape_exact f _,rfl,rfl,rfl⟩
  simp [groundChild,slot,elected,row,roleAt,scope,types,assoc,method]

theorem actual_child_has_authored_origin {f : Source} {seed : String} {w : Scope} {b : GroundChild}
    (h : groundChild f seed w = some b) :
    ∃ x, LeafWritten f seed w x ∧ ExactChild f seed w x b := by
  unfold groundChild at h
  obtain ⟨⟨m,e⟩,named,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,win,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨row,vr,h⟩ := Option.bind_eq_some_iff.mp h
  cases row <;> try contradiction
  case impl d =>
    obtain ⟨⟨ri,r⟩,role,h⟩ := Option.bind_eq_some_iff.mp h
    by_cases scope : d.scopes = []
    · by_cases cut : r.types.length = 1
      · simp only [scope,List.isEmpty_nil,Bool.not_true,cut,bne_self_eq_false,Bool.or_self,
          Bool.false_eq_true,ite_false] at h
        obtain ⟨ty,ht,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨bd,hb,h⟩ := Option.bind_eq_some_iff.mp h
        have wb := Option.some.inj h
        subst b
        refine ⟨⟨i,d,ri,r,m,e,ty,bd⟩,?_,rfl,rfl,tape_exact f _,rfl,rfl,rfl⟩
        exact ⟨named,(selected_iff f (.child w.role seed) i).mp win,vr,
          (role_lookup_iff f w.role ri r).mp role,scope,cut,
          (effective_type_iff f i ri r d m ty).mp ht,(effective_body_iff f i ri r d bd).mp hb⟩
      · simp [scope,cut] at h
    · have isNot : d.scopes.isEmpty = false := by cases d.scopes <;> simp_all
      simp [isNot] at h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
