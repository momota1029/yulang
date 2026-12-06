import CallEnvelope669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

structure LocatedCall where
  site : LexicalSite
  call : ScopedCall
  deriving DecidableEq, Repr

def acquireCall (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired) :
    Option LocatedCall := do
  let raw ← uniqueOriginal files q.file
  let site ← sourceSite x.packSites q
  let snap ← acquire x.parse x.roots x.recoveries
  let call ← checkCall q.file raw snap
  if site.window = call.argumentSite.physical.window then
    some ⟨site,call⟩
  else none

def LocatedWritten (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired)
    (out : LocatedCall) : Prop :=
  sitesFor x.packSites q = [out.site] ∧
  out.site.window = out.call.argumentSite.physical.window ∧
  ∃ raw snap tree, OriginalUnique files q.file raw ∧
    CaptureWritten x.parse x.roots x.recoveries snap ∧ CallWritten raw out.call ∧
    OriginalWindowGuard.OriginalWritten q.file raw snap tree ∧
    out.call.argumentSite.physical.proposal.spans = view tree

theorem locate_exact (files : List OriginalPayload) (q : OccurrenceQuery)
    (x : Acquired) (out : LocatedCall) :
    acquireCall files q x = some out ↔ LocatedWritten files q x out := by
  constructor
  · intro r
    unfold acquireCall at r
    obtain ⟨raw,gotRaw,after⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨site,gotSite,middle⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨snap,gotSnap,rhs⟩ := Option.bind_eq_some_iff.mp middle
    obtain ⟨call,gotCall,done⟩ := Option.bind_eq_some_iff.mp rhs
    split at done
    · rename_i same
      cases done
      obtain ⟨shape,tree,original,spans⟩ := (check_call_exact _ _ _ _).mp gotCall
      exact ⟨(unique_source_site _ _ _).mp gotSite,same,raw,snap,tree,
        (unique_original_iff _ _ _).mp gotRaw,(acquire_exact _ _ _ _).mp gotSnap,shape,original,spans⟩
    · contradiction
  · cases out with
    | mk site call =>
      rintro ⟨s,w,raw,snap,t,g,c,b,t',sp⟩
      have x1 := (unique_original_iff _ _ _).mpr g
      have x2 := (unique_source_site _ _ _).mpr s
      have x3 := (acquire_exact _ _ _ _).mpr c
      have x4 := (check_call_exact _ _ _ _).mpr ⟨b,t,t',sp⟩
      have same : site.window = call.argumentSite.physical.window := w
      simp [acquireCall,x1,x2,x3,x4,same]

def CertifiedRun (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Prop :=
  ∃ x out, fetch files q = some x ∧ LocatedWritten files q x out

def guardedReply
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Option (Reply Successful Fault) :=
  match old files q with
  | none => none
  | some (.resolved a) => some (.resolved a)
  | some (.diagnostic fs) =>
    if fs.isEmpty then none else do
      let x ← fetch files q
      let _ ← acquireCall files q x
      return .diagnostic fs

theorem raw_diagnostic_exact
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Fault) :
    guardedReply old fetch files q = some (.diagnostic fs) ↔
    old files q = some (.diagnostic fs) ∧ fs ≠ [] ∧ CertifiedRun fetch files q := by
  cases pre : old files q with
  | none => simp [guardedReply,pre]
  | some result =>
    cases result with
    | resolved a => simp [guardedReply,pre]
    | diagnostic oldPacket =>
      cases oldPacket with
      | nil =>
        simp [guardedReply,pre]
        exact fun e ne => False.elim (ne e)
      | cons f fs' =>
        constructor
        · intro r
          have tail : (fetch files q).bind (fun x =>
              (acquireCall files q x).bind (fun _ => some (Reply.diagnostic (Successful:=Successful) (f::fs')))) =
                some (Reply.diagnostic fs) := by simpa [guardedReply,pre] using r
          obtain ⟨x,h,t⟩ := Option.bind_eq_some_iff.mp tail
          obtain ⟨out,read,eq⟩ := Option.bind_eq_some_iff.mp t
          have same := Reply.diagnostic.inj (Option.some.inj eq)
          cases same
          exact ⟨rfl,by simp,x,out,h,(locate_exact _ _ _ _).mp read⟩
        · rintro ⟨eq,ne,x,out,read,ok⟩
          have p := (locate_exact _ _ _ _).mpr ok
          have same := Reply.diagnostic.inj (Option.some.inj eq)
          subst fs
          simp [guardedReply,pre,read,p]

theorem resolved_exact
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (a : Successful) :
    guardedReply old fetch files q = some (.resolved a) ↔ old files q = some (.resolved a) := by
  cases h : old files q with
  | none => simp [guardedReply,h]
  | some oldPacket =>
    cases oldPacket with
    | resolved prev => simp [guardedReply,h]
    | diagnostic fs =>
      cases f : fetch files q with
      | none => simp [guardedReply,h,f]
      | some x =>
        cases p : acquireCall files q x <;> simp [guardedReply,h,f,p]

/-- Submission checks exact packet identity, not just the list of its
members. All site and snapshot data are obtained before seeing a packet. -/
def submit [DecidableEq Successful] [DecidableEq Fault]
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (candidate : Reply Successful Fault) : Bool :=
  decide (guardedReply old fetch files q = some candidate)

theorem submission_diagnostic_exact [DecidableEq Successful] [DecidableEq Fault]
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Fault) :
    submit old fetch files q (.diagnostic fs) = true ↔
    old files q = some (.diagnostic fs) ∧ fs ≠ [] ∧ CertifiedRun fetch files q := by
  simp [submit,raw_diagnostic_exact]

theorem normal_submission_unchanged [DecidableEq Successful] [DecidableEq Fault]
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (a : Successful) :
    submit old fetch files q (.resolved a) = decide (old files q = some (.resolved a)) := by
  simp [submit,resolved_exact]

/-- The missing native parser proof stays an explicit parameter. In an
implementation it must relate a standalone source grammar to the verified
acquisition procedure, not be filled by a claimed snapshot. -/
theorem two_entrypoints_with_independent_source_contract [DecidableEq Successful] [DecidableEq Fault]
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (occurs : List OriginalPayload → OccurrenceQuery → Prop)
    (contract : ∀ files q, CertifiedRun fetch files q ↔ occurs files q)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Fault) :
    (guardedReply old fetch files q = some (.diagnostic fs) ↔
      old files q = some (.diagnostic fs) ∧ fs ≠ [] ∧ occurs files q) ∧
    (submit old fetch files q (.diagnostic fs) = true ↔
      old files q = some (.diagnostic fs) ∧ fs ≠ [] ∧ occurs files q) := by
  constructor
  · rw [raw_diagnostic_exact,contract]
  · rw [submission_diagnostic_exact,contract]

#print axioms locate_exact
#print axioms raw_diagnostic_exact
#print axioms resolved_exact
#print axioms submission_diagnostic_exact
#print axioms normal_submission_unchanged
#print axioms two_entrypoints_with_independent_source_contract

end Dots.I137.C669
