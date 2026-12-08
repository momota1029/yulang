import Yulang.I145LambdaPublicC698
import Yulang.I145EmitterReceiptC697

/-! Apply the constructor theorem to the existing symbolic-family send
AST. Neither the readback nor its proof dispatches on a fixture name. -/
namespace Yulang.I145.C698.Relation.Executed

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (Ready)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C690.Controls (send one)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C695.FamilyHandoff (run start authentic_models)
open Yulang.I143.C689

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def sendBody : Resolved 1 :=
  .handler .all 0 (.request 0 (.lit .unit)) (.var 0) (.app (.var 1) (.var 2))

theorem send_uses_data (out : Resolved 1) (same : out = sendBody) : DataPlus out := by
  cases same
  exact .handler _ _ (.request _ (.lit _)) (.var _) (.app (.var _) (.var _))

theorem send_opened : ∃ inner : Step 1,
    visit send.table [.mono (.var (localName 0))] sendBody 1 = some (inner,1) ∧
      Existing inner.code.ty := by
  exact ⟨_,rfl,.var _⟩

theorem real_send_checked : ∃ z, FiniteAdapter.checkedPreview send.table send.ast = some z := ⟨_,rfl⟩

theorem real_send_resumed : ∃ r : Receipt (Program.family (s := 1) send), run send = .resumed r := ⟨_,rfl⟩

theorem real_send_all_models :
    ∃ (r : Receipt (Program.family (s := 1) send))
      (z : {d : Ready 1 // FiniteAdapter.visible d = true}),
      run send = .resumed r ∧ FiniteAdapter.checkedPreview send.table send.ast = some z ∧
      start send = .deferred r.before ∧
      ∀ (v : Fin 1 → Common.Ty) (out : Computation),
        (r.before.Holds v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) ∧
        (r.plan.Up v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) := by
  obtain ⟨r,resume⟩ := real_send_resumed
  obtain ⟨z,published⟩ := real_send_checked
  obtain ⟨inner,saw,vis⟩ := send_opened
  have auth := authentic_models send r resume
  refine ⟨r,z,resume,published,auth.1,fun v out => ?_⟩
  have exactAt := checked_lexical_lambda send.table sendBody (send_uses_data _ rfl)
    inner saw vis z published v out
  rw [Yulang.I144.C693.GenericFamily.from_family_semantics] at exactAt
  have original := (Rejection.deferred_models r.before v out).trans exactAt
  exact ⟨original,(auth.2 v out).symm.trans original⟩

def savedValueBody : Resolved 1 :=
  .letE (.record 4 (.lit .bool) .emptyRecord)
    (.pair (.field 4 (.var 0)) (.var 1))

theorem saved_value_body_grammar : DataPlus savedValueBody :=
  .valueLet rfl (.record _ (.lit _) .empty) (.pair (.field _ (.var _)) (.var _))

theorem saved_value_body_exact :
    ∃ z : {d : Ready 0 // FiniteAdapter.visible d = true},
      FiniteAdapter.checkedPreview ([] : Table 0) (.lam savedValueBody) = some z ∧
        ∀ out : Computation,
          CommonEffectRecursiveSource.Typing [] [] (.lam savedValueBody.embed) out ↔
          ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap Fin.elim0) f out := by
  let chosen := @checked_lexical_lambda 0 [] savedValueBody saved_value_body_grammar _
    rfl (.pair (.base _) (.var _)) _ rfl Fin.elim0
  exact ⟨_,rfl,chosen⟩

#guard (FiniteAdapter.checkedPreview send.table send.ast).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) one.body).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) (.lam savedValueBody)).isSome

end Yulang.I145.C698.Relation.Executed
