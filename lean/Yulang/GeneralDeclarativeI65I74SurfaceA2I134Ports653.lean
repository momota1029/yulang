import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Visits653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

open I125Upper643 I133 I133.I136

def receiverWindow (a : ArgumentRead) : FileSite :=
  let lo := a.callSite.lo + ("my " ++ a.call.binding ++ " = (").utf8ByteSize
  {a.callSite with lo := lo, hi := lo + a.call.receiver.emit.utf8ByteSize}

/-- Independently compare the pre-projection receiver, method and binding
with the parsed old consumer, and bind both trace argument windows to their
precise original bytes. Check the selected first pattern and synthetic
second pattern independently of the old seat result. -/
def CrossPorts (a : ArgumentRead) (h : HeadRead) (f : Source2)
    (p : PhysicalPair635) (t : ScopedRoleTrace) : Prop :=
  f.consumer.first = a.call.receiver ∧
  f.consumer.method = a.call.method ∧ f.consumer.name = a.call.binding ∧
  f.consumer.second = .atom probeMarker probeTag ∧
  p.demandLeft.pattern = h.head.first ∧ p.demandRight.pattern = .nominal probeMarker ∧
  p.right.shape = .nominal probeMarker ∧
  t.arguments = [receiverWindow a,a.argumentSite]

instance (a : ArgumentRead) (h : HeadRead) (f : Source2)
    (p : PhysicalPair635) (t : ScopedRoleTrace) : Decidable (CrossPorts a h f p t) := by
  unfold CrossPorts; infer_instance

structure CheckedPorts where
  input : InputRead
  selection : AnchoredSelection
  report : Report635
  wire : Wire635
  owner : Nat
  source : Source2
  ports : PhysicalPair635
  deriving DecidableEq, Repr

/-- A keeper-only cross-read: both original lexical ports are independently
located, with the old positional wire left deliberately unchanged. -/
def runCheckedPorts (files : List OriginalFile) (q : OriginalOccurrence) : Option CheckedPorts := do
  let proj ← scopedShape files q
  let .resolved (.role report wire tr) ← runPilot651 proj.files proj.occurrence | none
  let .kept owner ← report.election | none
  let pack ← lexicalPack proj.files proj.occurrence
  let f ← decodeTrial pack.emit.toUTF8
  let pp ← recoverPhysical635 f wire owner
  let original ← reattachRoleTrace files proj tr
  let h ← selectedOriginal proj.input original
  let a := proj.input.argument
  let _ ← certifySlice files (receiverWindow a) a.call.receiver.emit
  if CrossPorts a h f pp original then
    some ⟨proj.input,⟨original,makeReceipt a h⟩,report,wire,owner,f,pp⟩
  else none

/-- Paired source boundaries from computed outputs, not from caller-supplied
head/location/physical-witness assumptions. The first structural visit is
valid in the old value environment at the actual unrewritten receiver.
The second value port is still a sentinel, NOT a typed original row port. -/
theorem checked_ports_original (files : List OriginalFile) (q : OriginalOccurrence)
    (out : CheckedPorts) (read : runCheckedPorts files q = some out) :
    ∃ (h : HeadRead) (l r : Shape),
      SourceIngress files q out.input ∧ h ∈ out.input.loaded ∧ visibleBinder h ∧
      OriginalHeadAt out.input.argument h ∧
      out.selection.receipt = makeReceipt out.input.argument h ∧
      out.report.election = some (.kept out.owner) ∧
      CrossPorts out.input.argument h out.source out.ports out.selection.trace ∧
      WindowInOriginal files out.input.argument.call.receiver.emit.toUTF8
        (receiverWindow out.input.argument) ∧
      (∃ chosen, out.selection.trace.selected = some chosen ∧ headerAtSite chosen h) ∧
      WrittenShape out.source out.input.argument.call.receiver l ∧
      out.ports.left.shape = l ∧
      RoleWireModelWritten643 out.source l r out.wire ∧
      AuthPhysical635 out.source l r out.owner out.ports := by
  unfold runCheckedPorts at read
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
  obtain ⟨proj,hproj,ans,ran,step⟩ := read
  cases ans with
  | staticRejected => contradiction
  | resolved outOld =>
    cases outOld with
    | upper => contradiction
    | role report wire tr =>
      simp only [Option.bind_eq_some_iff] at step
      obtain ⟨res,reportEq,tail⟩ := step
      cases res with
      | ambiguous => contradiction
      | rejectedK2 => contradiction
      | kept owner =>
        simp only [Option.bind_eq_some_iff] at tail
        obtain ⟨pack,hpack,f,hdecode,pp,hpp,orig,_,h,hh,s,hs,accepted⟩ := tail
        split at accepted
        · rename_i cross
          cases Option.some.inj accepted
          have same := (show scopedShapeOutcome files q = some (.resolved (.role report wire tr)) by
            simp [scopedShapeOutcome,hproj,ran])
          obtain ⟨proj',pack',f',_,_,l,r,read',source,packRead,sourceProof,models,_⟩ :=
            scoped_projected_role_certificate _ _ _ _ _ same
          cases Option.some.inj (hproj.symm.trans read')
          cases Option.some.inj (hpack.symm.trans packRead)
          have decode := written_decoder635 sourceProof.1.1 sourceProof.1.2.2
          cases Option.some.inj (hdecode.symm.trans decode)
          obtain ⟨rEntry,entry,arg,roster,fresh⟩ := source
          obtain ⟨mem,visible,location⟩ := selected_original_witness _ _ _ hh
          obtain ⟨_,_,_,target⟩ := roster_head_written roster h mem
          have hwritten : OriginalHeadAt proj.input.argument h := ⟨target,fresh h mem⟩
          have shapeW := sourceProof.1.2.2.2.2.2.2.2.1
          rw [cross.1] at shapeW
          have origBytes := certified_slice_in_original _ _ _ _ hs
          have phys := ((models owner).1 pp).mp hpp
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,physEq⟩ := phys
          refine ⟨h,l,r,⟨rEntry,entry,arg,roster,fresh⟩,mem,visible,hwritten,rfl,reportEq,cross,
            origBytes.1 ▸ origBytes.2,location,shapeW,?_,models,((models owner).1 pp).mp hpp⟩
          rw [physEq]
          rfl
        · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
