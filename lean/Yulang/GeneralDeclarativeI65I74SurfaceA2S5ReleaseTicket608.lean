import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ParentSound608

/-! A checked release is a further stage after the fitted parent write.
The independent authored source trace is matched to the actual readbacks
and physical sites, not used as an outside plan or a raw Packet. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key labelKey)

def enumCtor (f : File) (n : String) : Option Nat := (enumAtName f n).map key

def releaseLink (f : File) (result : PostedParent) (pick : Pick) (after : After) : Prop :=
  match pick.child,after.writes,after.whereDone,after.grant with
  | some leaf,[x,y],some cl,some grant =>
    let old := result.plan.child
    let d := old.input.child.demand
    pick.root.source = d.parent.implOwner ∧ pick.root.ordinal = d.parent.ordinal ∧
    leaf.source = old.writerOwner ∧ leaf.ordinal = old.writerOrdinal ∧
    x.writer = old.writerOwner ∧ x.ordinal = old.writerOrdinal ∧ x.rhsSite = old.input.writer.mark.span ∧
    y.writer = result.plan.source.source ∧ y.ordinal = result.plan.source.implOrdinal ∧
    y.rhsSite = result.plan.source.mark.span ∧
    labelKey x.field = old.input.produced.name ∧ labelKey y.field = result.plan.equation.name ∧
    enumCtor f x.chosenValue = some result.childAfter ∧ enumCtor f y.chosenValue = some result.parentAfter ∧
    cl.parent = pick.root.source ∧ cl.leaf = leaf.source ∧ cl.value = x.chosenValue ∧
    cl.clause.startByte = d.clauseByte ∧ cl.equationSite = old.input.whereSite.mark.span ∧
    labelKey cl.field = old.input.expected.name ∧
    grant.root = y.writer ∧ grant.child = x.writer ∧ grant.value = y.chosenValue ∧
    grant.outputSite = y.rhsSite ∧ grant.outName = y.field ∧
    after.steps = [pickStamp pick.root,pickStamp leaf,.write x,.settled cl,.write y,.release grant]
  | _,_,_,_ => False

instance (f : File) (r : PostedParent) (s : Pick) (a : After) : Decidable (releaseLink f r s a) := by
  unfold releaseLink
  split <;> infer_instance

structure ReleaseTicket where
  post : PostedParent
  pick : Pick
  after : After
  rawAddresses : List Nat
  rawSteps : List Step
  deriving DecidableEq, Repr

def readReleaseTicket (b : ByteArray) (q : Nat) : Option ReleaseTicket := do
  let result ← readParentAfterWrite b q
  let (p,_) ← rosterOriginal b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  let .accepted pick after := I116.sourceOutcome f c | none
  if releaseLink f result pick after then
    return ⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def checkReleaseTicket (b : ByteArray) (q : Nat) (t : ReleaseTicket) : Bool :=
  readReleaseTicket b q == some t

theorem release_ticket_recomputes_from_the_original_file
    {b : ByteArray} {q : Nat} {t : ReleaseTicket} :
    checkReleaseTicket b q t = true ↔ readReleaseTicket b q = some t := by
  simp [checkReleaseTicket]

structure ExactReleaseTicket (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (t : ReleaseTicket) : Prop where
  post : ExactParentPost b f q c p t.post
  independent : I116.SourceAccepts f c t.pick t.after
  actual : releaseLink f t.post t.pick t.after
  addr : t.rawAddresses = List.range (I116.authoredBaseRows f q c).length
  emptyRawSteps : t.rawSteps = []

/-- Soundness for this release ticket only, not the fixed I116 Packet
and Report completeness claim. The real reads and fit are conclusions. -/
theorem a_checked_release_has_exact_original_trace_and_fitted_post_writes
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ReleaseTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (checked : checkReleaseTicket b q t = true) :
    ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      ExactReleaseTicket b f q c p t := by
  have ran := release_ticket_recomputes_from_the_original_file.mp checked
  cases post : readParentAfterWrite b q with
  | none => simp [readReleaseTicket,post] at ran
  | some result =>
    obtain ⟨p,ss,ready,ex,twoRows⟩ :=
      successful_original_parent_post_write_certifies_the_two_rows auth call post
    have plainCall : atStmt f q = some (.call c) := call
    have originalFile := ex.prepared.fromSource.1
    cases chosen : I116.sourceOutcome f c with
    | noPositiveTrace => simp [readReleaseTicket,post,ready,originalFile,plainCall,chosen] at ran
    | incompleteAfterPick pick => simp [readReleaseTicket,post,ready,originalFile,plainCall,chosen] at ran
    | outputMismatch pick a e => simp [readReleaseTicket,post,ready,originalFile,plainCall,chosen] at ran
    | accepted pick after =>
      by_cases matched : releaseLink f result pick after
      · have eq : (⟨result,pick,after,p.scheme.originalPrefix.eqAddresses,
              p.scheme.originalPrefix.preSteps⟩ : ReleaseTicket) = t := by
          simpa [readReleaseTicket,post,ready,originalFile,plainCall,chosen,matched] using ran
        subst t
        have rawExact := ex.prepared.scheme.prefixExact
        refine ⟨p,ss,ready,ex,⟨twoRows,chosen,matched,?_,rawExact.2.2.2.2.2.2.2.1⟩⟩
        rw [rawExact.2.2.2.2.2.1,rawExact.2.2.1]
      · simp [readReleaseTicket,post,ready,originalFile,plainCall,chosen,matched] at ran

theorem the_actual_closed_mismatch_has_no_release_ticket
    {b : ByteArray} {q : Nat} {x : PostedLiteral} {a e : Nat}
    (late : readAfterWrite b q = some (x,.closed a e false)) :
    readReleaseTicket b q = none := by
  simp [readReleaseTicket,the_actual_closed_mismatch_can_never_write_a_parent_output late]

theorem a_release_ticket_cannot_replay_at_a_second_original_call
    {b : ByteArray} {f : File} {q q' : Nat} {c c' : Call} {t : ReleaseTicket}
    (auth : AuthoredFile b f) (left : CallAt f q c) (right : CallAt f q' c')
    (different : q ≠ q') (checked : checkReleaseTicket b q t = true) :
    checkReleaseTicket b q' t = false := by
  cases other : checkReleaseTicket b q' t with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,a⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes auth left checked
    obtain ⟨_,_,_,_,b⟩ := a_checked_release_has_exact_original_trace_and_fitted_post_writes auth right other
    exact False.elim (different
      (a.post.original.settled.written.sameCall.symm.trans b.post.original.settled.written.sameCall))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
