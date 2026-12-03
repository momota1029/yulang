import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectOutput609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectReference609

/-! Check an independently authored no-child event list against the
actual direct effect; never synthesize a where/discharge or a grant. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 PreHead PostOutput
open SurfaceA1Goal570 (key labelKey)

def childlessEffectLink (f : File) (result : DirectResult) (root : Entry) (after : After) : Prop :=
  root.source = result.root.seat.implOwner ∧ root.ordinal = result.root.seat.ordinal ∧
  root.declaration.whereClause = none ∧ after.whereDone = none ∧ after.grant = none ∧
  match result.action,after.writes with
  | .noOutput,[] => after.steps = [pickStamp root]
  | .literal e r _ val,[w] =>
    w.writer = r.source ∧ w.ordinal = r.implOrdinal ∧ w.rhsSite = r.mark.span ∧
    labelKey w.field = e.name ∧ enumCtor f w.chosenValue = some val ∧
    after.steps = [pickStamp root,.write w]
  | _,_ => False

instance (f : File) (result : DirectResult) (root : Entry) (after : After) :
    Decidable (childlessEffectLink f result root after) := by
  unfold childlessEffectLink
  split <;> infer_instance

structure ChildlessTicket where
  post : DirectResult
  root : Entry
  after : After
  rawAddresses : List Nat
  rawSteps : List Step
  deriving DecidableEq, Repr

def readChildlessTicket (b : ByteArray) (q : Nat) : Option ChildlessTicket := do
  let result ← readDirectResult b q
  let (p,_) ← rosterOriginal b q
  let f := p.origins.file
  let .call c ← atStmt f q | none
  let .accepted ⟨root,none⟩ after := I116.sourceOutcome f c | none
  if childlessEffectLink f result root after then
    return ⟨result,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  else none

def checkChildlessTicket (b : ByteArray) (q : Nat) (t : ChildlessTicket) : Bool :=
  readChildlessTicket b q == some t

theorem checking_childless_ticket_recomputes_original_effect
    {b : ByteArray} {q : Nat} {t : ChildlessTicket} :
    checkChildlessTicket b q t = true ↔ readChildlessTicket b q = some t := by
  simp [checkChildlessTicket]

structure ExactChildlessTicket (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (t : ChildlessTicket) : Prop where
  result : ExactDirectResult b f q c p t.post
  independent : I116.SourceAccepts f c ⟨t.root,none⟩ t.after
  effect : childlessEffectLink f t.post t.root t.after
  rawAddresses : t.rawAddresses = List.range (I116.authoredBaseRows f q c).length
  rawSteps : t.rawSteps = []

theorem a_checked_childless_ticket_has_its_exact_original_effect
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {t : ChildlessTicket}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (ok : checkChildlessTicket b q t = true) :
    ∃ p, rosterOriginal b q = some (p,[t.post.root.seat]) ∧ ExactChildlessTicket b f q c p t := by
  have ran := checking_childless_ticket_recomputes_original_effect.mp ok
  cases read : readDirectResult b q with
  | none => simp [readChildlessTicket,read] at ran
  | some direct =>
    obtain ⟨p,roster,ex⟩ := a_successful_direct_result_certifies_its_actual_original_output auth call read
    have ofFile := ex.exactRoot.pre.exactRoster.prepared.fromSource.1
    have onCall : atStmt f q = some (.call c) := call
    cases source : I116.sourceOutcome f c with
    | noPositiveTrace => simp [readChildlessTicket,read,roster,ofFile,onCall,source] at ran
    | incompleteAfterPick pick => simp [readChildlessTicket,read,roster,ofFile,onCall,source] at ran
    | outputMismatch pick written expected =>
      simp [readChildlessTicket,read,roster,ofFile,onCall,source] at ran
    | accepted pick after =>
      obtain ⟨root,child⟩ := pick
      cases child with
      | some leaf => simp [readChildlessTicket,read,roster,ofFile,onCall,source] at ran
      | none =>
        by_cases linked : childlessEffectLink f direct root after
        · have same : (⟨direct,root,after,p.scheme.originalPrefix.eqAddresses,
                p.scheme.originalPrefix.preSteps⟩ : ChildlessTicket) = t := by
            simpa [readChildlessTicket,read,roster,ofFile,onCall,source,linked] using ran
          subst t
          have h := ex.exactRoot.pre.exactRoster.prepared.scheme.prefixExact
          refine ⟨p,roster,⟨ex,source,linked,?_,h.2.2.2.2.2.2.2.1⟩⟩
          rw [h.2.2.2.2.2.1,h.2.2.1]
        · simp [readChildlessTicket,read,roster,ofFile,onCall,source,linked] at ran

theorem a_childless_ticket_is_specific_to_its_original_call
    {b : ByteArray} {f : File} {q q' : Nat} {c c' : Call} {t : ChildlessTicket}
    (auth : AuthoredFile b f) (atLeft : CallAt f q c) (atRight : CallAt f q' c')
    (distinct : q ≠ q') (ok : checkChildlessTicket b q t = true) :
    checkChildlessTicket b q' t = false := by
  cases h : checkChildlessTicket b q' t with
  | false => rfl
  | true =>
    obtain ⟨_,_,left⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth atLeft ok
    obtain ⟨_,_,right⟩ := a_checked_childless_ticket_has_its_exact_original_effect auth atRight h
    exact False.elim (distinct (left.result.atCall.symm.trans right.result.atCall))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
