import Yulang.GeneralDeclarativeI65I74SurfaceTapePieceTokens591
import Yulang.GeneralDeclarativeI65I74SurfaceAcceptedWhereAlignment591

/-! A positive report reads the actual emitted syntax child at each
original owner and exact site. Numeric spans alone never produce a read. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1 S1.S2 S1.S2.S3 S1.S2.S3.Runner588 S1.S2.S3.Acceptance589

def printedChild (owner : Nat) (s : Span) (part : Piece) (token : String) : Child :=
  ⟨owner,⟨s,token.toByteArray.data.toList⟩,part⟩

theorem tape_reads_original_piece_and_token {f : File} {q : Nat} {c : Call}
    {t : Tape} {i : Nat} {s : Span} {part : Piece} {tok : String}
    (tape : ExactTape f q c t) (auth : OriginalPieceAt f i part s) (bytes : BytesAt f s tok) :
    t.child i part.site = some (printedChild i s part tok) := by
  apply Decoder574.find_child_present (x := printedChild i s part tok) tape.childrenExact
  exact ⟨auth,(congrArg (fun b : ByteArray => b.data.toList) bytes).symm⟩

def bodyChild (b : BodyOrigin) : Child :=
  printedChild b.sourceDecl b.rhs.span (.memberQuoted b.rhs.value) (quoted b.rhs.value)

theorem written_body_is_read_at_its_original_emitted_child {f : File} {q : Nat} {c : Call}
    {t : Tape} {b : BodyOrigin} {s : Span} {d : Impl}
    (tape : ExactTape f q c t) (body : WrittenBody f b s d) :
    t.child b.sourceDecl .implMember = some (bodyChild b) := by
  obtain ⟨_,⟨row,loc,atSpan,tag⟩,rhs,lex,bytes⟩ := body
  have boundary : Span.inside row.span b.rhs.span = true := by
    rw [atSpan,rhs]
    exact lex.2.2.1
  exact tape_reads_original_piece_and_token (part := .memberQuoted b.rhs.value) tape
    ⟨row,loc,boundary,by simp only [tag,rhs]⟩ bytes

def ReportTapeReads (t : Tape) (q : Nat) (r : SelectedReport) : Prop :=
  (∃ c, t.child q .callRhs = some (printedChild q r.callSite .callExpr (CallText c)) ∧
    t.child q .receiverItem = some (printedChild q c.item.span (.listItem c.item.value) (operandText c.item.value))) ∧
  t.child r.rootBody.sourceDecl .implMember = some (bodyChild r.rootBody) ∧
  match r.child with
  | none => t.child r.rootBody.sourceDecl .literalWhere = none
  | some (_,span,b) => ∃ cl,
      t.child r.rootBody.sourceDecl .literalWhere =
        some (printedChild r.rootBody.sourceDecl span (.clause cl) (clauseText cl)) ∧
      t.child b.sourceDecl .implMember = some (bodyChild b)

theorem byte_receipt_reads_the_same_original_tape_children {f : File} {q : Nat}
    {c : Call} {t : Tape} {r : SelectedReport}
    (tape : ExactTape f q c t) (proofAt : ByteReceipt f q r) :
    ReportTapeReads t q r := by
  obtain ⟨row,call,s,d,atRow,hasCall,site,bytes,callBytes,root,whereReport⟩ := proofAt
  have ownCall : OriginalPieceAt f q .callExpr r.callSite := by
    refine ⟨row,atRow,?_,?_⟩
    · rw [site]; exact callBytes.2.2.2.1
    · simp only [hasCall]; exact site
  have ownItem : OriginalPieceAt f q (.listItem call.item.value) call.item.span := by
    have bounds : Span.inside row.span call.item.span = true := by
      have a := of_decide_eq_true callBytes.2.2.2.1
      have b := of_decide_eq_true callBytes.2.2.2.2
      unfold Span.inside
      apply decide_eq_true
      exact ⟨Nat.le_trans a.1 b.1,b.2.1,Nat.le_trans b.2.2 a.2.2⟩
    exact ⟨row,atRow,bounds,by simp only [hasCall]⟩
  refine ⟨⟨call,tape_reads_original_piece_and_token tape ownCall bytes,
    tape_reads_original_piece_and_token tape ownItem callBytes.2.2.1⟩,
    written_body_is_read_at_its_original_emitted_child tape root,?_⟩
  obtain ⟨top,topAt,topSpan,topTag⟩ := root.2.1
  cases hc : r.child with
  | none =>
    have absent : d.prereq = none := by simpa only [WrittenPrerequisite,hc] using whereReport
    apply Decoder574.find_child_absent tape.childrenExact
    intro part span atSite wrote
    cases part <;> try contradiction
    case clause cl =>
      obtain ⟨top',orig,_,eq⟩ := wrote
      have same := Option.some.inj (orig.symm.trans topAt)
      subst top'
      simp only [topTag] at eq
      rw [absent] at eq
      contradiction
  | some child =>
    rcases child with ⟨slot,span,leaf⟩
    obtain ⟨cl,ls,impl,_,atSpan,hasCl,clBytes,inSpan,_,_,leafRead⟩ :=
      (show ∃ cl ls impl, slot = 0 ∧ span = cl.span ∧ d.prereq = some cl ∧
        BytesAt f span (clauseText cl.value) ∧ Span.inside s span = true ∧
        span.endByte ≤ d.rhs.span.startByte ∧ impl.roleName = cl.value.roleName ∧
        WrittenBody f leaf ls impl from by simpa only [WrittenPrerequisite,hc] using whereReport)
    have ownWhere : OriginalPieceAt f r.rootBody.sourceDecl (.clause cl.value) span := by
      refine ⟨top,topAt,topSpan.symm ▸ inSpan,?_⟩
      simp only [topTag,atSpan]
      exact hasCl.trans (by cases cl; rfl)
    exact ⟨cl.value,tape_reads_original_piece_and_token tape ownWhere clBytes,
      written_body_is_read_at_its_original_emitted_child tape leafRead⟩

theorem positive_file_gate_has_one_shared_tape_and_stage_with_exact_authored_reads
    {f : File} {q : Nat} {r : SelectedReport} {w : SurfaceWire}
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ c t p s, Emit574.emit f q = some t ∧ ExactTape f q c t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage f q c p s ∧ ReportTapeReads t q r ∧ SelectedWhereAlignment f s r := by
  have sc := ((original_file_gate_iff_written_file_reference ..).mp ok).1
  obtain ⟨c,t,p,s,call,em,low,stage,cover,bytes,aligned⟩ :=
    original_file_positive_acceptance_agrees_with_actual_stage_bytes ok
  have real : Emit574.emittedTape f q = t := Option.some.inj em
  have exactTape := real ▸ Emit574.executable_tape_has_every_original_field sc call
  exact ⟨c,t,p,s,em,exactTape,low,stage,cover,byte_receipt_reads_the_same_original_tape_children exactTape bytes,aligned⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
