import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Separate652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.RowFlowSchemes

/-- Local consequence of every accepted row receipt: actual written load
scope, both checked original input sides, distinct physical keys, and all
row models. This neither asks for nor reconstructs an election. -/
theorem checked_receipt_origin_and_all_models (files : List OriginalFile)
    (q : OriginalOccurrence) (receipt : Receipt)
    (accepted : checkReceipt files q receipt = true) :
    ∃ r c b first,
      EntryReadWritten files q.path r ∧
      c ∈ r.children ∧ b ∈ c.blocks ∧
      receipt.argument.validWindows r.file = true ∧
      (splitAll b.text "\n").head? = some first ∧
      readRowHead first = some receipt.head.head ∧
      checkToken c.file receipt.head.headerSite first = true ∧
      checkToken c.file receipt.head.binderSite ("'" ++ receipt.head.head.binder) = true ∧
      receipt.head.head.nominal = receipt.argument.nominal ∧
      receipt.kind = .row ∧ receipt.polarity = .positive ∧
      receipt.edges = edges receipt.argument receipt.head ∧
      positionKey receipt.argument receipt.head .argument ≠
        positionKey receipt.argument receipt.head .head ∧
      (∀ assignment, SourceRows receipt.argument.body assignment ↔
        assignment.atSlot .seed = receipt.argument.body.seed ∧
        ∃ parameter,
          instantiate rowSetAlgebra (rowScheme receipt.argument receipt.head) parameter =
            assignment) := by
  obtain ⟨p,h,seen,member,packet⟩ := (check_receipt_exact _ _ _).mp accepted
  obtain ⟨r,entry,argument,heads⟩ := input_read_written_scope _ _ _ seen
  rw [heads] at member
  obtain ⟨c,child,b,block,read,nominal⟩ := read_loaded_head_has_parent r p.argument h member
  obtain ⟨first,line,parsed,header,binder⟩ := read_head_checks_original_windows _ _ _ read
  subst receipt
  exact ⟨r,c,b,first,entry,child,block,argument,line,parsed,header,binder,nominal,
    rfl,rfl,rfl,(fun eq => by cases position_key_injective _ _ eq),
    source_computed_scheme_exact _ _⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
