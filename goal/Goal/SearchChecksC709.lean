import Goal.ApplyPrincipal
import Goal.ClosedBounds
import Goal.ChecksC705

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SearchChecksC709

open LexicalWitness
open scoped ChecksC705
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

def env : Env := ⟨[],[]⟩
def useBoth : Expr := .lam (.letE (.app (.lam (.var 0)) (.var 0))
  (.record [(0,.field (.var 0) 0),(1,.field (.var 0) 1)]))

abbrev sharedRecordPacket : Scheme :=
  ⟨8,[.subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
      .subtype (.param 1) (.record (.cons 0 (.param 4) .nil)),
      .subtype (.param 1) (.record (.cons 1 (.param 6) .nil))],
    .arrow (.param 0) (.record (.cons 0 (.param 4) (.cons 1 (.param 6) .nil)))⟩

theorem both_fields_use_one_slot :
    MixedMono.runLexical env useBoth = some sharedRecordPacket := by decide +kernel

theorem fieldwise_proposals_miss_shared_model :
    (proposals sharedRecordPacket).any (verifies sharedRecordPacket) = false ∧
      checksMixed sharedRecordPacket = false :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem merged_shape_verifies :
    verifies sharedRecordPacket (combinedProjectionProposal sharedRecordPacket) = true := rfl

theorem actual_shared_record_return :
    Impl.infer env useBoth = .ok sharedRecordPacket := by
  decide +kernel

def concreteRecord : MonoTy := .record (.cons 0 .unit (.cons 1 .unit .nil))

abbrev concreteInstance : MonoTy :=
  .arrow (PolarView.demandView concreteRecord) concreteRecord

def groundPiece (i : Fin 8) : MonoTy :=
  if i.val < 3 then concreteRecord else .unit

def groundModel : Lexical.Assignment 8 := fun
  | .producer,i => groundPiece i
  | .demand,i => PolarView.demandView (groundPiece i)

theorem inhabited_model_for_two_labels : sharedRecordPacket.Instance concreteInstance := by
  have coherent : Intro.Compatible groundModel := fun i => PolarView.demandView_guarantees (groundPiece i)
  exact checked_instance sharedRecordPacket groundModel coherent rfl

theorem fixed_typing_and_coverage :
    Typing env useBoth concreteInstance ∧
      ∀ t, Typing env useBoth t → ∃ u, sharedRecordPacket.Instance u ∧ Subtype u t :=
  ⟨(Impl.implemented_returns_are_sound _ _ _ actual_shared_record_return).2 _ inhabited_model_for_two_labels,
    ApplyPrincipal.returned_is_principal _ _ _ actual_shared_record_return⟩

def mixedPacket : Scheme :=
  ⟨3,[.accepts (.record (.cons 0 (.param 2) .nil)) (.param 0),.accepts .unit (.param 0),
      .subtype (.arrow .int .bool) (.arrow (.param 2) (.param 0))],.param 0⟩

theorem mixing_genuinely_adds_a_candidate :
    (proposals mixedPacket).any (verifies mixedPacket) = false ∧
      verifies mixedPacket (combinedProjectionProposal mixedPacket) = false ∧
      checksMixed mixedPacket = true ∧ ∃ t, mixedPacket.Instance t :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,checksMixed_instance _ (by decide +kernel)⟩

end Yulang.Goal.SearchChecksC709
