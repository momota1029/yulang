import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Lexical631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124

def RawLeaf.restore (l : RawLeaf) (t : I122.TypeEvidence) (b : I122.BodyEvidence) : LeafOrigin :=
  ⟨l.row,l.impl,l.roleRow,l.role,l.slot,l.expectation,t,b⟩

def forgetLeaf (l : LeafOrigin) : RawLeaf :=
  ⟨l.row,l.impl,l.holder,l.role,l.slot,l.expectation⟩

def RawProducer.restore (x : RawProducer) (lt : I122.TypeEvidence) (lb : I122.BodyEvidence)
    (rt : I122.TypeEvidence) (rb : I122.BodyEvidence) (q : Option Reservation) : ProducerOrigin :=
  ⟨x.seedName,x.seedTag,x.seed,x.root,x.impl,x.roleRow,x.role,x.parameter,x.l,x.r,
    x.left.restore lt lb,x.right.restore rt rb,x.output,x.nominalRhs,x.outputName,
    x.outputTag,x.outputEnum,q⟩

def forgetProducer (x : ProducerOrigin) : RawProducer :=
  ⟨x.seedName,x.seedTag,x.seed,x.root,x.impl,x.rootRoleAt,x.role,x.parameter,x.l,x.r,
    forgetLeaf x.left,forgetLeaf x.right,x.output,x.nominalRhs,x.outputName,
    x.outputTag,x.outputEnum⟩

theorem restore_leaf_written {f : Source} {seed : String} {w : Scope} {l : RawLeaf}
    {a : String} (h : RawLeafWritten f seed w l) (t : RawType f l.role l.impl l.slot a) :
    ∃ te be, LeafWritten f seed w (l.restore te be) ∧ te.nominal = a := by
  obtain ⟨wn,sole,row,role,scopes,types,bd⟩ := h
  obtain ⟨te,ht,eq⟩ := (type_from_bytes_iff f l.row l.roleRow l.role l.impl l.slot a).mp t
  obtain ⟨be,hb⟩ := (body_from_bytes_iff f l.row l.roleRow l.role l.impl).mp bd
  exact ⟨te,be,⟨wn,(soleHead_iff f _ _).mp sole,row,role,scopes,types,ht,hb⟩,eq⟩

theorem forget_leaf_written {f : Source} {seed : String} {w : Scope} {l : LeafOrigin}
    (h : LeafWritten f seed w l) :
    RawLeafWritten f seed w (forgetLeaf l) ∧ RawType f l.role l.impl l.slot l.ty.nominal := by
  obtain ⟨wn,sole,row,role,scopes,types,t,b⟩ := h
  exact ⟨⟨wn,(soleHead_iff f _ _).mpr sole,row,role,scopes,types,
    (body_from_bytes_iff f l.row l.holder l.role l.impl).mpr ⟨l.body,b⟩⟩,
    (type_from_bytes_iff f l.row l.holder l.role l.impl l.slot l.ty.nominal).mpr ⟨l.ty,t,rfl⟩⟩

theorem rawPlacement_builds {f : Source} {p : ProjectionAt} {x : RawProducer}
    (lt : I122.TypeEvidence) (lb : I122.BodyEvidence)
    (rt : I122.TypeEvidence) (rb : I122.BodyEvidence) (h : RawPlacement f p x) :
    ∃ q,ProducerProjectionWritten f p (x.restore lt lb rt rb q) := by
  rcases h with ⟨away,outputs,types⟩ | ⟨owner,ord,ne,outputs,types,k,w,ri,hr,link⟩
  · exact ⟨none,away,outputs,types⟩
  · refine ⟨some (reserveFromHolder f p x.impl k w ri),owner,ord,ne,outputs,types,
      holder_builds_reservation hr,?_⟩
    exact link

theorem legacyPlacement_forgets {f : Source} {p : ProjectionAt} {x : ProducerOrigin}
    (h : ProducerProjectionWritten f p x) : RawPlacement f p (forgetProducer x) := by
  cases eq : x.projected with
  | none =>
    rw [ProducerProjectionWritten,eq] at h
    exact Or.inl h
  | some q =>
    rw [ProducerProjectionWritten,eq] at h
    obtain ⟨owner,ord,ne,outputs,types,res,link⟩ := h
    obtain ⟨k,w,ri,hw,hk,hri⟩ := reservation_recovers_holder res
    refine Or.inr ⟨owner,ord,ne,outputs,types,k,w,ri,hw,?_⟩
    rw [hk,hri] at link
    exact link

/-- Build the old ground producer judgment internally from original
declarations. No old effective-origin, expanded equality or fitted
environment is a premise to this bridge. -/
theorem rawProducer_constructs_legacy {f : Source} {p : ProjectionAt} {x : RawProducer}
    (h : RawProducerWritten f p x) :
    ∃ z,forgetProducer z = x ∧ ProducerWritten f p z := by
  obtain ⟨rx,seed,sole,row,head,role,scopes,lbind,rbind,ret,nodb,body,left,right,
    ⟨a,b,lt,rt,agree,rl,rr,ro⟩,enum,place⟩ := h
  obtain ⟨lty,lby,lw,le⟩ := restore_leaf_written left lt
  obtain ⟨rty,rby,rw,re⟩ := restore_leaf_written right rt
  obtain ⟨q,qp⟩ := rawPlacement_builds lty lby rty rby place
  refine ⟨x.restore lty lby rty rby q,rfl,rx,seed,(soleHead_iff f _ _).mp sole,row,head,role,
    scopes,lbind,rbind,ret,nodb,body,lw,rw,?_,enum,qp⟩
  refine ⟨lexicalEnvironment x.left.expectation x.right.expectation a b,?_,?_,?_,?_⟩
  · change Reads _ x.left.expectation lty.nominal; rw [le]; exact authored_read_lifts agree rl
  · change Reads _ x.right.expectation rty.nominal; rw [re]; exact authored_read_lifts agree rr
  · exact authored_read_lifts agree ro
  · exact fun v hv => lexical_environment_support _ _ _ _ v hv

/-- Erase every produced field and recover exactly the lexical producer
obligations from the earlier certified ground producer. -/
theorem legacyProducer_recovers_raw {f : Source} {p : ProjectionAt} {z : ProducerOrigin}
    (h : ProducerWritten f p z) : RawProducerWritten f p (forgetProducer z) := by
  obtain ⟨rx,seed,sole,row,head,role,scopes,lbind,rbind,ret,nodb,body,lw,rw,
    ⟨env,rl,rr,ro,supp⟩,enum,place⟩ := h
  have lt := forget_leaf_written lw
  have rt := forget_leaf_written rw
  refine ⟨rx,seed,(soleHead_iff f _ _).mpr sole,row,head,role,scopes,lbind,rbind,ret,nodb,body,
    lt.1,rt.1,?_,enum,legacyPlacement_forgets place⟩
  exact ⟨z.left.ty.nominal,z.right.ty.nominal,lt.2,rt.2,reads_recover_agreement rl rr,
    reads_recover_authored rl rr supp rl,reads_recover_authored rl rr supp rr,
    reads_recover_authored rl rr supp ro⟩

theorem rawProducer_execution_iff {f : Source} {p : ProjectionAt} :
    (∃ x,RawProducerWritten f p x) ↔ ∃ b,produce f p = some b := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨z,_,hz⟩ := rawProducer_constructs_legacy h
    obtain ⟨b,hb,_⟩ := authored_producer_replays hz
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    obtain ⟨z,hz,_⟩ := actual_producer_has_origin hb
    exact ⟨forgetProducer z,legacyProducer_recovers_raw hz⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
