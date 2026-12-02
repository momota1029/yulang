import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePrincipalGoal582

/-! Slot descent of the independently written payload. This does not
produce a typed tape classifier, solve the graph, or add reverse edges. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

def componentOfPrefix (p : TypedPrefix) (r : RecTyping) : ValueComponent :=
  ⟨r.returnedSlot,r.rhsSlot,p.call.itemSlot,r.fieldKey⟩

theorem component_of_written_payload_preserves_all_edges
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (raw : WrittenPayload f q c t p r) :
    originalEdges.map (fun (l,u) => ((componentOfPrefix p r).physical l,
      (componentOfPrefix p r).physical u)) = p.intervals :=
  raw.endpoints.symm

theorem component_of_written_payload_has_distinct_physical_nodes
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (raw : WrittenPayload f q c t p r) :
    Function.Injective (componentOfPrefix p r).physical := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ret,rhs,_,_⟩ :=
    (raw.prefixExact.recursiveDeclarations r).mp raw.recursiveEntry
  have at0 : r.returnedSlot % 4 = 0 := by rw [ret]; unfold returned; omega
  have at1 : r.rhsSlot % 4 = 1 := by rw [rhs]; unfold rhsType; omega
  have at2 : p.call.itemSlot % 4 = 3 := by
    rw [raw.prefixExact.exactOccurrence.itemSlot]
    unfold itemType
    omega
  let keyOf (n : Fin 3) :=
    let code := (componentOfPrefix p r).physical n % 4
    if code = 3 then 2 else code
  have decode : ∀ n : Fin 3, keyOf n = n.val := by
    intro n
    have bound := n.isLt
    have h : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
    rcases h with h | h | h
    · have e : n = retNode := Fin.ext h
      subst n
      change (if r.returnedSlot % 4 = 3 then 2 else r.returnedSlot % 4) = 0
      simp [at0]
    · have e : n = rhsNode := Fin.ext h
      subst n
      change (if r.rhsSlot % 4 = 3 then 2 else r.rhsSlot % 4) = 1
      simp [at1]
    · have e : n = itemNode := Fin.ext h
      subst n
      change (if p.call.itemSlot % 4 = 3 then 2 else p.call.itemSlot % 4) = 2
      simp [at2]
  intro i j h
  have e : keyOf i = keyOf j := by unfold keyOf; rw [h]
  exact Fin.ext ((decode i).symm.trans (e.trans (decode j)))

theorem component_excludes_the_reverse_raw_rhs_edge : (retNode,rhsNode) ∉ originalEdges := by
  decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
