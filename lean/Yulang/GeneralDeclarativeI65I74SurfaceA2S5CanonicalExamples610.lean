import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CanonicalRefusal610
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectExamples609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S4 S5 Childless Packet609 PostOutput
open Childless.Examples
set_option maxRecDepth 26000
set_option maxHeartbeats 260000000

/-- Test claims are constructed from the independent written reference,
with explicitly supplied numeric slots. They never call the checker or
the two post-write readers to manufacture expected answers. -/
def referenceClaim (f : File) (q : Nat) (c : Call)
    (slots : List Nat) : Option (Report × I116.FileWire) := do
  let anchor ← f.rows[q]?
  let .accepted s a := I116.sourceOutcome f c | none
  let w : Wire := ⟨0,s.root.ordinal,s.child.map Entry.ordinal,
    ((I116.authoredEntries f).filterMap fun e =>
      if e.declaration.role == s.root.declaration.role then
        some (e.ordinal,I116.appliesToReceiver s.root.declaration.role c.method e) else none),
    (match s.root.declaration.whereClause,c.operand with
     | some cl,.variant n _ => ((I116.authoredEntries f).filterMap fun e =>
         if e.declaration.role == cl.role then some (e.ordinal,e.declaration.head == .named n) else none)
     | _,_ => []),
    slots.zip a.writes,a.steps⟩
  return (⟨c.span anchor.span,sourceDict s,s.root.declaration.rhsSpan s.root.span,
      s.child.map (fun x => x.declaration.rhsSpan x.span),a.steps⟩,
    ⟨w,List.range (I116.authoredBaseRows f q c).length,[]⟩)

def acceptClaim (f : File) (q : Nat) (claim : Option (Report × I116.FileWire)) : Bool :=
  match claim with
  | none => false
  | some (r,w) => I116.checkOriginalFile runner f q r w

def zeroClaim := referenceClaim keepsRec 11 keepCall []
def oneClaim := referenceClaim actualDirect609 4 recLabelCall [24]
def twoRoseClaim := referenceClaim positive 11 seedCall [58,62]
def twoStoneClaim := referenceClaim releaseStone 11 stoneCall [60,62]

def HasCheckedClaim (f : File) (q : Nat) : Prop :=
  ∃ r w, I116.checkOriginalFile runner f q r w = true

private theorem positive_authored_call_has_a_checked_claim
    {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f) (call : CallAt f q c)
    (ok : ∃ s a, I116.SourceAccepts f c s a) : HasCheckedClaim f q := by
  obtain ⟨s,a,pos⟩ := ok
  obtain ⟨_,r,w,_,_,_,_,_,checked⟩ :=
    scoped_canonical_original_file_checker_holds.2 f q c s a sc call pos
  exact ⟨r,w,checked⟩

private theorem static_outcome_is_a_positive_source
    {f : File} {c : Call} (h : ∃ s a, I116.sourceOutcome f c = .accepted s a) :
    ∃ s a, I116.SourceAccepts f c s a := h

theorem fixed_actual_keep_direct_and_ground_branches_have_checked_claims :
    HasCheckedClaim keepsRec 11 ∧ HasCheckedClaim actualDirect609 4 ∧
    HasCheckedClaim positive 11 ∧ HasCheckedClaim releaseStone 11 := by
  refine ⟨positive_authored_call_has_a_checked_claim recursive_contrasts_stay_in_scope.1
          (show CallAt keepsRec 11 keepCall from rfl) ?_,
    positive_authored_call_has_a_checked_claim actual_direct_file_has_original_scope
      (show CallAt actualDirect609 4 recLabelCall from rfl) ?_,
    positive_authored_call_has_a_checked_claim positive_actual_canonical_grammar positive_call_at_11 ?_,
    positive_authored_call_has_a_checked_claim release_actual_canonical_grammar release_call_at_11 ?_⟩
  · exact ⟨actualPick keepsRec keepCall,actualAfter keepsRec keepCall,by decide⟩
  · exact ⟨actualPick actualDirect609 recLabelCall,actualAfter actualDirect609 recLabelCall,by decide⟩
  · exact ⟨actualPick positive seedCall,actualAfter positive seedCall,by decide⟩
  · exact ⟨actualPick releaseStone stoneCall,actualAfter releaseStone stoneCall,by decide⟩

theorem actual_closed_mismatch_refuses_every_positive_report_and_wire (r : Report) (w : I116.FileWire) :
    checkOriginalBytes wrongAzure.text.toByteArray 11 r w = false := by
  apply original_bytes_with_late_output_mismatch_refuse_every_claim
    (authored_scope_has_exact_range literal_match_and_mismatch_stay_in_scope.2)
    (show CallAt wrongAzure 11 seedCall from rfl)
    (s := actualPick wrongAzure seedCall) (x := "rose") (y := "azure")
  decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610.Examples
