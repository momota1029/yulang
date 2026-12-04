import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Defaults628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Physical628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
open SurfaceA1Goal570 (receiverType)

def expectedWire (f : Document) (c : Claim) (a : Originals) : Wire :=
  let projection := projectionOrigin f c.parent a.parentImpl a.parentOutput a.param a.member
  let g := generatedAt f c.parent
  let p := parentAt f c.parent
  let issuer : Issuer := ⟨f.producerAt,c.parent⟩
  ⟨tape f (.listMethod f.producer.method),tape f (.child a.childName a.seed),
    tape f (.listMethod f.consumer.method),
    ⟨⟨c.parent,0,scopeOrigin f c.parent a.parentImpl a.param a.childName,
      a.holderRow,a.member,projection,a.param,g⟩,a.member,g,p⟩,
    a.outType,a.childBody,a.nextBody,
    [⟨g,projection,.nominal a.outType.enumRow⟩,⟨p,projection,.singletonList a.outType.enumRow⟩],
    issuer,true,⟨issuer,p,useOrigin f f.producer.binding,1⟩,none,.singletonList a.outType.enumRow,
    ⟨p,receiverType f.consumerAt,.equal⟩⟩

theorem expected_wire_exact (f : Document) (c : Claim) (a : Originals) :
    ExactWire f c a (expectedWire f c a) :=
  ⟨tape_exact _ _,tape_exact _ _,tape_exact _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem authored_realizes_after_ordinary_projection_and_release {f : Document} {c : Claim}
    {a : Originals} (h : Authored f c a) :
    realize f f.consumerAt = some (c,expectedWire f c a) := by
  have seed := (enum_lookup_iff f a.seed a.seedTag a.seedRow).mpr h.seed
  have root := (selected_iff f (.listMethod f.producer.method) c.parent).mpr h.parentElection
  have left := (selected_iff f (.child a.childName a.seed) c.child).mpr h.childElection
  have next := (selected_iff f (.listMethod f.consumer.method) c.next).mpr h.nextElection
  have parent := (role_lookup_iff f a.parentImpl.role a.parentRoleRow a.parentRole).mpr h.parentRole
  have holder := (role_lookup_iff f a.childName a.holderRow a.holder).mpr h.holderRole
  have nextRole := (role_lookup_iff f a.nextImpl.role a.nextRoleRow a.nextRole).mpr h.nextRole
  have pos := h.parent
  have cp := h.child
  have np := h.next
  unfold WrittenImpl at pos cp np
  have hi : c.parent < f.size := by
    have pp := (List.getElem?_eq_some_iff.mp pos).choose
    unfold Document.size
    omega
  obtain ⟨dt,member⟩ := h.holderMember
  have pickType := (completed_type_is_written_choice member).mpr h.typeChoice
  have pickMethod := (completed_method_is_written_choice f a.holderRow c.child a.holder a.childImpl
    a.childBody).mpr h.bodyChoice
  have pickNext := (completed_method_is_written_choice f a.nextRoleRow c.next a.nextRole a.nextImpl
    a.nextBody).mpr h.nextBodyChoice
  have only := (projection_scope_iff f c.parent).mpr h.onlyProjection
  obtain ⟨old,written,state,solved,read⟩ :=
    fresh_local_projection_and_release f c.parent a.seedRow a.outType.enumRow hi
  have bindings := beq_false_of_ne h.distinctBindings
  unfold realize
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,h.producerShape,h.consumerShape,bindings,
    Bool.false_or,seed,root,pos,h.parentHead,parent,h.scope,h.projection,h.outerBody,h.outerSignature,
    h.outerReturns,h.noParentDefaultBody,Option.isSome_none,only,Bool.not_true,Bool.or_self,
    holder,member,left,cp,h.childNoScope,pickType,pickMethod,Option.bind_eq_bind,Option.bind_some]
  simp only [before628,afterChild628,afterProducer628] at old written solved
  -- The two executable writes and then the fresh ordinary solve.
  rw [written]
  simp only [Option.bind_some]
  rw [solved]
  simp only [Option.bind_some,read,next,np,nextRole,h.noNextScope,h.noNextOutput,h.noNextType,
    Option.isSome_none,Bool.or_self,Bool.false_eq_true,ite_false,pickNext,old,expectedWire]
  have pc := h.producerAt
  have qc := h.consumerAt
  cases c
  simp_all [Option.pure_def]

theorem decoded_authored_has_a_checked_report {bytes : ByteArray} {f : Document}
    {c : Claim} {a : Originals} (d : I122.decode bytes = some f) (h : Authored f c a) :
    ∃ w, ExactWire f c a w ∧ checkOriginal bytes f.consumerAt c w = true := by
  refine ⟨expectedWire f c a,expected_wire_exact _ _ _,?_⟩
  simp only [checkOriginal,d,Option.bind_eq_bind,Option.bind_some,
    authored_realizes_after_ordinary_projection_and_release h,decide_true]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
