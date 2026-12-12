import Goal.ChecksC705
import Goal.CapturedChecksC708

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Yulang.Goal.BottomRepairChecksC708

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open ChecksC706 ChecksC707

abbrev inputEnv : Env := ⟨[⟨0,.arrow .int .int⟩,⟨0,.arrow .bool .bool⟩],[]⟩

def incompatibleCalls : Expr :=
  .record [(0,.app (.var 2) (.var 0)),(1,.app (.var 3) (.var 0))]

def sharedBottom : Expr :=
  .lam (.letE (.app idExpr (.var 0)) incompatibleCalls)

def cannotUseBoolAsBottom : Expr := .lam (.letE (knownId (.bool true)) incompatibleCalls)

abbrev packet : Scheme :=
  ⟨12,[
    .subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
    .subtype (.arrow .int .int) (.arrow (.param 4) (.param 5)),
    .accepts (.param 1) (.param 4),
    .subtype (.arrow .bool .bool) (.arrow (.param 8) (.param 9)),
    .accepts (.param 1) (.param 8)],
    .arrow (.param 0) (.record (.cons 0 (.param 5) (.cons 1 (.param 9) .nil)))⟩

abbrev wanted : MonoTy := .arrow .never (.record (.cons 0 .int (.cons 1 .bool .nil)))

private def known (p : Polarity) (i : Fin 12) : Ty Empty p :=
  if i.val<3 then .never else
  if i.val=4 ∨ i.val=5 then .int else
  if i.val=8 ∨ i.val=9 then .bool else .any

private theorem compatible : Intro.Compatible known := by
  intro i c k q seen
  by_cases small : i.val<3
  · simp only [known,ite_eq_left small] at seen ⊢
    exact FunctionOrder.neverProbe c k q
  · by_cases ints : i.val=4 ∨ i.val=5
    · simp only [known,ite_eq_right small,ite_eq_left ints] at seen ⊢
      exact PolarView.demandView_guarantees (.int : MonoTy) c k q seen
    · by_cases bools : i.val=8 ∨ i.val=9
      · simp only [known,ite_eq_right small,ite_eq_right ints,ite_eq_left bools] at seen ⊢
        exact PolarView.demandView_guarantees (.bool : MonoTy) c k q seen
      · simp only [known,ite_eq_right small,ite_eq_right ints,ite_eq_right bools] at seen ⊢
        exact Intro.anyCompatible i c k q seen

theorem bottom_model_exists : packet.Instance wanted :=
  LexicalWitness.checked_instance packet known compatible rfl

theorem actual_packet_generated :
    ∃ raw : Lexical.Packet (MixedMono.bodyWidth inputEnv sharedBottom),
      MixedMono.emit inputEnv (MixedMono.bank inputEnv sharedBottom) [] 0 sharedBottom = some raw ∧
      packet = ⟨_,raw.bounds,raw.body⟩ := by
  exact ⟨_,rfl,rfl⟩

private def earlier : Bool :=
  LexicalWitness.verifies packet (LexicalWitness.proposal packet) ||
  LexicalWitness.verifies packet (LexicalWitness.guidedProposal packet) ||
  LexicalWitness.verifies packet (LexicalWitness.backwardsProposal packet) ||
  LexicalWitness.verifies packet (LexicalWitness.sourceOrderProposal packet) ||
  LexicalWitness.verifies packet (LexicalWitness.seededProposal packet) ||
  LexicalWitness.verifies packet (LexicalWitness.reverseSeededProposal packet)

theorem proposals_miss_an_existing_model : earlier = false := rfl

theorem conflict_reaches_the_identity_triplet :
    (LexicalWitness.bottomSlots packet).contains 0 = true ∧
    (LexicalWitness.bottomSlots packet).contains 1 = true ∧
    (LexicalWitness.bottomSlots packet).contains 2 = true := ⟨rfl,rfl,rfl⟩

theorem new_proposal_is_actually_checked :
    LexicalWitness.checksBottom packet = true := rfl

theorem actual_bottom_entry_now_accepts : Impl.infer inputEnv sharedBottom = .ok packet := by
  decide +kernel

theorem original_shared_bottom_typing : Typing inputEnv sharedBottom wanted :=
  (Impl.implemented_returns_are_sound _ _ _ actual_bottom_entry_now_accepts).2 _ bottom_model_exists

#guard succeeds inputEnv sharedBottom
#guard !succeeds inputEnv cannotUseBoolAsBottom

def repeatIdentity : Nat → Expr → Expr
  | 0,arg => arg
  | k+1,arg => .app idExpr (repeatIdentity k arg)

def throughRelays (n : Nat) : Expr :=
  .lam (.letE (repeatIdentity (n+1) (.var 0)) incompatibleCalls)

def nominalEnv : Env :=
  ⟨[⟨0,.arrow (.nominal 0) .int⟩,⟨0,.arrow (.nominal 1) .bool⟩],
    [⟨[[]]⟩,⟨[[]]⟩]⟩

#guard (List.range 5).all (fun n => succeeds inputEnv (throughRelays n))
#guard succeeds nominalEnv sharedBottom

end Yulang.Goal.BottomRepairChecksC708
