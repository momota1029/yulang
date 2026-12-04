import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ProducerTrace623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Ingress622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

open SurfaceA1Goal570 (receiverType itemType)

set_option maxHeartbeats 1300000 in
theorem realized_read_trace623 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (hq : 0 < q) (h : realize f q = some (c,w)) :
    ∃ d : Imp, ∃ l r : Clause, ∃ out : String, ∃ rhs : Rhs, ∃ item lv rv ov : Nat,
      ImpAt f c.root d ∧
      c.producer = q-1 ∧ c.consumer = q ∧
      w.writes = releasedPhysicalWrites623 f c.root d l r out rhs lv rv ov ∧
      let root := receiverType c.producer
      let it := itemType c.producer
      let read := receiverType q
      let stem : Assignment := [(root,.singletonList item),(it,.nominal item)]
      let applied := stem ++ w.writes.map (fun z => (z.address,.nominal z.value))
      let atOut := I118.address f.length c.root .parent
      w.beforeHead = none ∧
      ∃ solved, solveSingleGround applied ⟨atOut,read,.equal⟩ = some solved ∧
        known solved read = some (.nominal w.afterHead) ∧
        w.affiliation = rootEdge solved root it ∧
        w.returnPaths = groundReturns w.affiliation [root,it,read] := by
  obtain ⟨hp,hi⟩ := read_slot_distinct623 (p:=q-1) (q:=q) (by omega)
  have empty (item : Nat) :
      known [(receiverType (q-1),.singletonList item),(itemType (q-1),.nominal item)]
        (receiverType q) = none := by
    simp [known,List.find?,beq_false_of_ne (Ne.symm hp),beq_false_of_ne (Ne.symm hi)]
  unfold realize at h
  simp only [empty] at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only
        [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals
    exact ⟨_,_,_,_,_,_,_,_,_,by (unfold ImpAt; assumption),rfl,rfl,rfl,
      rfl,_,by assumption,by assumption,rfl,rfl⟩

/-- In an actual accepted replay the recomputed endpoint is the third
write, not the old receiver. The physical graph is exactly the singleton
list-introduction edge and has no return. -/
theorem realized_ground_endpoint_is_the_applied_root_write623
    {bytes : ByteArray} {f : File} {q : Nat} {c : Claim} {w : Wire}
    (canonical : CanonicalSource bytes f q) (h : realize f q = some (c,w)) :
    w.beforeHead = none ∧ w.writes.getLast?.map Write.value = some w.afterHead ∧
      w.affiliation = [(receiverType c.producer,itemType c.producer)] ∧
      (∀ pos, ¬ NonemptyWalk w.affiliation pos pos) ∧ w.returnPaths = [] := by
  obtain ⟨d,l,r,out,rhs,item,lv,rv,ov,atD,prod,_,writes,before,solved,run,read,aff,returns⟩ :=
    realized_read_trace623 canonical.2.1 h
  have hi : c.root < f.length := (List.getElem?_eq_some_iff.mp atD).choose
  have hpq : c.producer < q := by have hq := canonical.2.1; omega
  have hq : q < f.length := by have n := canonical.2.2.1; omega
  obtain ⟨_,_,s,run',read',aff',noPath,nonePath⟩ :=
    post_write_ground_replay623 f c.root c.producer q item lv rv ov d l r out rhs hi hpq hq
  have outEq : ov = w.afterHead := by
    rw [writes,run'] at run
    have eqs := Option.some.inj run
    rwa [← eqs,read',Option.some.injEq,I118.Ground.nominal.injEq] at read
  have eqs : s = solved := by
    rw [writes,run'] at run
    exact Option.some.inj run
  subst solved
  refine ⟨before,?_,aff.trans aff',?_,?_⟩
  · rw [writes,←outEq]
    rfl
  · rw [aff]
    exact noPath
  · rw [returns,aff]
    exact nonePath _

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
