import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveWholeSource583
import Yulang.GeneralDeclarativeI65I74SurfaceS1ReplayCheck574

/-! Direct executable composition from an original Tape to the regular
scheme. Interface refusing forged tapes is a separate wrapper. Neither
path queries the role engine or inspects a where demand. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

def inferWrittenRecursiveScheme (t : Tape) : Option (ValueComponent × Scheme) := do
  let a ← lowerWrittenRecursiveComponent t
  let s ← RegularSchemeInference.infer rowCheck a.graph originalEdges itemNode
  pure (a,s)

theorem written_source_executes_the_real_solver
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (raw : WrittenPayload f q c t p r) :
    inferWrittenRecursiveScheme t =
      some (componentOfPrefix p r,fromKnownCache (componentOfPrefix p r)) := by
  unfold inferWrittenRecursiveScheme
  rw [actual_source_operand_selects_the_exact_written_receipt raw]
  change (RegularSchemeInference.infer rowCheck (componentOfPrefix p r).graph originalEdges itemNode).bind
      (fun s => some (componentOfPrefix p r,s)) = _
  rw [(actual_solver_gives_the_regular_principal_solution (componentOfPrefix p r)).actualInference]
  rfl

theorem actual_original_source_produces_a_certified_executable_result
    {f : File} {q : Nat} {c : Call} {t : Tape} {n : String} {arg : Nat}
    (sc : SyntaxScope f) (ca : CallAt f q c) (ht : ExactTape f q c t)
    (operand : c.item.value = .recCall n arg) :
    ∃ (a : ValueComponent) (s : Scheme), inferWrittenRecursiveScheme t = some (a,s) ∧
      RegularSolution a s := by
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca ht operand
  exact ⟨componentOfPrefix p r, fromKnownCache (componentOfPrefix p r),
    written_source_executes_the_real_solver raw, actual_solver_gives_the_regular_principal_solution _⟩

theorem actual_written_enum_cannot_enter_the_recursive_solver
    {f : File} {q : Nat} {c : Call} {t : Tape} {n tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (ht : ExactTape f q c t)
    (operand : c.item.value = .variant n tag) :
    inferWrittenRecursiveScheme t = none := by
  obtain ⟨p,low,correct⟩ := Lower576.lower_of_exact_source sc ca ht
  have e := correct.exactOccurrence.itemOrigin
  cases k : p.call.item with
  | writtenEnum i n' tag' =>
    simp [inferWrittenRecursiveScheme,lowerWrittenRecursiveComponent,low,k]
  | earlierReturn owner n' par arg =>
    simp [WrittenItem,operand,k] at e

/-- Canonical source read-back precedes inference for tapes obtained
from outside the S1 emitter. This does not authenticate a remote source. -/
def checkedInferWrittenRecursiveScheme (t : Tape) : Option (ValueComponent × Scheme) := do
  let f ← Source576.fileFromTape t
  if Emit574.checkSourceTape f t.callOwner t then inferWrittenRecursiveScheme t else none

theorem checked_inference_accepts_original_source
    {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (ca : CallAt f q c) (ht : ExactTape f q c t) :
    checkedInferWrittenRecursiveScheme t = inferWrittenRecursiveScheme t := by
  have checked : Emit574.checkSourceTape f t.callOwner t = true := by
    rw [ht.actualCall.1]
    exact (Emit574.check_source_tape_exact f q t).mpr ⟨c,sc,ca,ht⟩
  simp [checkedInferWrittenRecursiveScheme,Source576.fileFromTape_exact ht,checked]

theorem checked_inference_does_not_accept_erased_written_links
    {f : File} {q : Nat} {c : Call} {t : Tape} {a : Link}
    (ht : ExactTape f q c t) (link : OriginalLink f a) :
    checkedInferWrittenRecursiveScheme {t with links := []} = none := by
  let u := {t with links := []}
  have source : Source576.fileFromTape u = some f := by
    change Source576.fileFromTape t = some f
    exact Source576.fileFromTape_exact ht
  have test : Emit574.checkSourceTape f q u = false :=
    Emit574.check_source_tape_rejects (fun _ _ ex =>
      List.not_mem_nil ((ex.allLinks a).mpr link))
  have hq : u.callOwner = q := ht.actualCall.1
  change checkedInferWrittenRecursiveScheme u = none
  simp [checkedInferWrittenRecursiveScheme,source,hq,test]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
