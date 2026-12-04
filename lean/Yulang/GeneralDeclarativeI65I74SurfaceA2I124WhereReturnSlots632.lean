import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDemand631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 780000

private theorem find_captured_name632 (cs : List Captured)
    (uniqueNames : (cs.map Captured.name).Nodup) (c : Captured) (seen : c ∈ cs) :
    cs.find? (fun x => x.name == c.name) = some c := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rcases List.mem_cons.mp seen with rfl | rest
    · simp [List.find?_cons]
    · have hn := List.nodup_cons.mp (show (a.name :: cs.map Captured.name).Nodup from uniqueNames)
      have ne : a.name ≠ c.name := by
        intro eq
        apply hn.1
        exact List.mem_map.mpr ⟨c,rest,eq.symm⟩
      simp [List.find?_cons,ne,ih hn.2 rest]

/-- An actual child input reaches the cyclic root iff that written
input is a variable whose unique captured value is that very cycle.
Neither a nominal nor a wrapping list/record gains a root return. -/
theorem resolve_where_cycle_exact632 (cs : List Captured)
    (uniqueNames : (cs.map Captured.name).Nodup) (p : Pat) (node : Nat) :
    resolveWhereArg cs p = some (.cycle node) ↔
      ∃ binder c,p = .var binder ∧ c ∈ cs ∧ c.name = binder ∧ c.shape = .cycle node := by
  constructor
  · intro h
    cases p with
    | var binder =>
      cases he : cs.find? (fun x => x.name == binder) with
      | none => simp [resolveWhereArg,he] at h
      | some c =>
        have value : c.shape = .cycle node := by simpa [resolveWhereArg,he] using h
        have hit := List.find?_eq_some_iff_append.mp he
        have name : c.name = binder := beq_iff_eq.mp hit.1
        exact ⟨binder,c,rfl,List.mem_of_find?_eq_some he,name,value⟩
    | nominal n => simp [resolveWhereArg] at h
    | list a => cases hq : resolveWhereArg cs a <;> simp [resolveWhereArg,hq] at h
    | record n a => cases hq : resolveWhereArg cs a <;> simp [resolveWhereArg,hq] at h
  · rintro ⟨binder,c,rfl,hc,rfl,val⟩
    simp [resolveWhereArg,find_captured_name632 cs uniqueNames c hc,val]

/-- Exact provenance of one reached where input. The child ordinal and
the argument index are the actual occurrences from the source lists,
and the recorded byte span is that very clause, not the output label. -/
theorem reached_where_written_slot632 (f : Source2) (owner : Nat) (d : Impl2)
    (cs : List Captured) (uniqueNames : (cs.map Captured.name).Nodup) (res : WhereReturn) :
    res ∈ reachedWhere f owner d cs ↔
      ∃ k w j binder c node,
        d.wheres[k]? = some w ∧ w.args[j]? = some (.var binder) ∧
        c ∈ cs ∧ c.name = binder ∧ c.shape = .cycle node ∧
        res = ⟨owner,k,j,whereSite2 f owner d k w,node⟩ := by
  constructor
  · intro h
    obtain ⟨⟨w,k⟩,kw,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨p,j⟩,jp,hit⟩ := List.mem_filterMap.mp hm
    change (match resolveWhereArg cs p with
      | some (.cycle n) => some (⟨owner,k,j,whereSite2 f owner d k w,n⟩ : WhereReturn)
      | _ => none) = some res at hit
    cases hx : resolveWhereArg cs p with
    | none => simp [hx] at hit
    | some shape =>
      cases shape with
      | nominal n => simp [hx] at hit
      | list n => simp [hx] at hit
      | record n v => simp [hx] at hit
      | cycle n =>
        obtain ⟨binder,c,rfl,hc,cn,cv⟩ := (resolve_where_cycle_exact632 cs uniqueNames p n).mp hx
        have atW : d.wheres[k]? = some w := List.mem_zipIdx_iff_getElem?.mp kw
        have atArg : w.args[j]? = some (.var binder) := List.mem_zipIdx_iff_getElem?.mp jp
        exact ⟨k,w,j,binder,c,n,atW,atArg,hc,cn,cv,(Option.some.inj (by simpa only [hx] using hit)).symm⟩
  · rintro ⟨k,w,j,binder,c,n,atW,atArg,hc,cn,cv,rfl⟩
    apply List.mem_flatMap.mpr
      ⟨(w,k),List.mem_zipIdx_iff_getElem?.mpr atW,?_⟩
    apply List.mem_filterMap.mpr
      ⟨(.var binder,j),List.mem_zipIdx_iff_getElem?.mpr atArg,?_⟩
    have run := (resolve_where_cycle_exact632 cs uniqueNames (.var binder) n).mpr
      ⟨binder,c,rfl,hc,cn,cv⟩
    change (match resolveWhereArg cs (.var binder) with
      | some (.cycle x) => some (⟨owner,k,j,whereSite2 f owner d k w,x⟩ : WhereReturn)
      | _ => none) = _
    rw [run]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
