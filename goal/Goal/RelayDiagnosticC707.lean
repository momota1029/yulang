import Goal.ChecksC705
import Goal.MissedWitnessC707

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RelayDiagnosticC707

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
open ChecksC706 ChecksC707 Lexical

abbrev inner : Expr := knownId (.bool true)
abbrev rhs : Expr := .app idExpr inner
abbrev body : Expr := .app (.var 1) (.var 0)

abbrev rhsPacket : Scheme :=
  Apply.packet idScheme (idApplied (.bool true)) (.param 0) (.param 0)

abbrev whole : Scheme := ⟨6,[
  .accepts (.param 1) (.param 0),
  .accepts .bool (.param 1),
  .subtype (.arrow .bool .int) (.arrow (.param 2) (.param 3)),
  .accepts (.param 0) (.param 2)], .param 3⟩

theorem rhs_returns : Impl.infer projectionCallEnv rhs = .ok rhsPacket :=
  Impl.keepBase _ _ _ rfl

private def concrete (p : Polarity) (i : Fin 6) : Ty Empty p :=
  if i.val=3 then .int else .bool

private theorem compatible : Intro.Compatible concrete := by
  intro i c k q h
  by_cases index : i.val=3
  · simp [concrete,index] at h ⊢
    exact PolarView.demandView_guarantees (.int : MonoTy) c k q h
  · simp [concrete,index] at h ⊢
    exact PolarView.demandView_guarantees (.bool : MonoTy) c k q h

theorem real_finite_model : whole.Instance .int :=
  LexicalWitness.checked_instance whole concrete compatible rfl

private def earlier (scheme : Scheme) : Bool :=
  LexicalWitness.verifies scheme (LexicalWitness.proposal scheme) ||
  LexicalWitness.verifies scheme (LexicalWitness.guidedProposal scheme) ||
  LexicalWitness.verifies scheme (LexicalWitness.backwardsProposal scheme) ||
  LexicalWitness.verifies scheme (LexicalWitness.sourceOrderProposal scheme) ||
  LexicalWitness.verifies scheme (LexicalWitness.seededProposal scheme)

theorem all_five_miss : earlier whole = false := rfl

theorem emission_did_not_fail :
    ∃ p, SharedMono.emit projectionCallEnv (Intro.signatureCapacity projectionCallEnv.locals)
       (SharedMono.anchor projectionCallEnv rhsPacket body) rhsPacket.parameters body = some p ∧
      SharedMono.build projectionCallEnv rhsPacket body p = whole := by
  exact ⟨_, rfl,rfl⟩

theorem actual_returns : Impl.infer projectionCallEnv (.letE rhs body) = .ok whole := by
  decide +kernel

private theorem rhs_bool_instance : rhsPacket.Instance .bool := by
  refine ⟨fun _ _ => .bool,?_,?_,rfl⟩
  · intro i c k q h
    exact PolarView.demandView_guarantees (.bool : MonoTy) c k q h
  · intro b mem
    change b ∈ [Bound.accepts (.param 1) (.param 0),Bound.accepts .bool (.param 1)] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> exact (GroundCheck.accepts_iff _ _).mp rfl

theorem actually_typable : Typing projectionCallEnv (.letE rhs body) .int := by
  apply LocalTyping.letMono (type := .bool)
  · exact (Impl.implemented_returns_are_sound _ _ _ rhs_returns).2 .bool rhs_bool_instance
  · apply LocalTyping.app (input := .bool)
    · apply LocalTyping.var (binding := .signature takesBool) rfl (BindingTyping.signature ?_)
      refine ⟨fun _ i => i.elim0,fun i => i.elim0,by simp, rfl⟩
    · exact LocalTyping.check (LocalTyping.var rfl BindingTyping.mono)
        ((GroundCheck.accepts_iff _ _).mp rfl)


theorem reverse_pass_finds_model :
    LexicalWitness.verifies whole (LexicalWitness.reverseSeededProposal whole) = true :=
  rfl

def iterId : Nat → Expr → Expr
  | 0,e => e
  | n+1,e => .app idExpr (iterId n e)

def passSharedArgument (n : Nat) : Expr := .letE (iterId n yes) body
def passSharedFunction (n : Nat) : Expr :=
  .letE (iterId n (.var 0)) (.app (.var 0) yes)

#guard succeeds projectionCallEnv (.letE rhs body)
#guard !succeeds projectionCallEnv (.letE rhs (.app (.var 0) yes))
#guard (List.range 6).all (fun n => succeeds projectionCallEnv (passSharedArgument n))
#guard (List.range 6).all (fun n => succeeds projectionCallEnv (passSharedFunction n))

end Yulang.Goal.RelayDiagnosticC707
