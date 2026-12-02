import Yulang.GeneralDeclarativeI65I74SurfaceGroupedSelection593

/-! Link addresses and token addresses are different types. A shared
packet key allows both views to be checked but never substitutes one
view for the other. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 S2 S2.S3 Provenance591

abbrev ByteAddress := Nat × Site
abbrev ByteRow := ByteAddress × Option Child

def bytesView (t : Tape) (sites : List ByteAddress) : List ByteRow :=
  sites.map fun d => (d,t.child d.1 d.2)

def reportByteSites (q : Nat) (r : SelectedReport) : List ByteAddress :=
  [(q,.callRhs),(q,.receiverItem),(r.rootBody.sourceDecl,.implMember),
   (r.rootBody.sourceDecl,.literalWhere)] ++
  match r.child with
  | none => []
  | some (_,_,b) => [(b.sourceDecl,.implMember)]

def checkJointViews (f : File) (q : Nat) (t : Tape)
    (linkGroups : List (List Address)) (byteGroups : List (List ByteAddress))
    (p : Pieces) (rows : List (List ByteRow)) : Bool :=
  check f q t linkGroups p && decide (rows = byteGroups.map (bytesView t))

theorem written_byte_receipt_reads_only_the_declared_addresses
    {t u : Tape} {q : Nat} {r : SelectedReport}
    (same : ∀ d ∈ reportByteSites q r, t.child d.1 d.2 = u.child d.1 d.2) :
    ReportTapeReads t q r ↔ ReportTapeReads u q r := by
  have ca := same (q,.callRhs) (by simp [reportByteSites])
  have ir := same (q,.receiverItem) (by simp [reportByteSites])
  have mem := same (r.rootBody.sourceDecl,.implMember) (by simp [reportByteSites])
  have cl := same (r.rootBody.sourceDecl,.literalWhere) (by simp [reportByteSites])
  unfold ReportTapeReads
  dsimp only at ca ir mem cl
  rw [ca,ir,mem]
  cases shape : r.child with
  | none => simp [cl]
  | some child =>
    obtain ⟨i,span,b⟩ := child
    have ch := same (b.sourceDecl,.implMember) (by simp [reportByteSites,shape])
    dsimp only at ch
    simp only [cl,ch]

theorem jointly_verified_views_preserve_each_covered_byte_child
    {f : File} {q : Nat} {t u : Tape}
    {ls : List (List Address)} {bs : List (List ByteAddress)}
    {p : Pieces} {rows : List (List ByteRow)}
    (hot : checkJointViews f q t ls bs p rows = true)
    (cold : checkJointViews f q u ls bs p rows = true)
    {ds : List ByteAddress} (group : ds ∈ bs) {d : ByteAddress} (address : d ∈ ds) :
    t.child d.1 d.2 = u.child d.1 d.2 := by
  have a := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hot).2
  have b := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp cold).2
  have h := List.map_eq_map_iff.mp (a.symm.trans b) ds group
  exact (Prod.mk.inj (List.map_eq_map_iff.mp h d address)).2

theorem actual_original_positive_reads_survive_only_two_independently_covered_views
    {f : File} {q : Nat} {c : Call} {t u : Tape} {r : SelectedReport}
    {p : TypedPrefix} {st : Stage} {role : Nat} {name : String}
    {ls : List (List Address)} {bs : List (List ByteAddress)}
    {packet : Pieces} {rows : List (List ByteRow)}
    (real : OriginalPositiveLinkReplay f q r c t p st role name)
    (hot : checkJointViews f q t ls bs packet rows = true)
    (cold : checkJointViews f q u ls bs packet rows = true)
    (linksCovered : ∀ k ∈ chosenSites q r p.call.item, ∃ d ∈ ls, k ∈ d)
    (bytesCovered : ∀ k ∈ reportByteSites q r, ∃ d ∈ bs, k ∈ d) :
    SelectedLinkReceipt u q st r p.call.item role ∧ ReportTapeReads u q r := by
  refine ⟨(selected_receipt_can_read_composed_verified_groups
    (Bool.and_eq_true_iff.mp hot).1 (Bool.and_eq_true_iff.mp cold).1 linksCovered).mp real.selectionUses,
    (written_byte_receipt_reads_only_the_declared_addresses ?_).mp real.bytes⟩
  intro d mem
  obtain ⟨chunk,group,addr⟩ := bytesCovered d mem
  exact jointly_verified_views_preserve_each_covered_byte_child hot cold group addr

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
