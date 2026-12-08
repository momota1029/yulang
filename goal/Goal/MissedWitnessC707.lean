import Goal.ChecksC707

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MissedWitnessC707

open ChecksC706 ChecksC707

def rhs : Expr := .app idExpr (.var 0)
def expression : Expr := .letE rhs (.app (.var 0) yes)
abbrev rhsScheme : Scheme :=
  Apply.packet idScheme ⟨0,[],.arrow .bool .int⟩ (.param 0) (.param 0)

abbrev packet : Scheme := ⟨4,[
  .accepts (.arrow .bool .int) (.param 0),
  .subtype (.param 0) (.arrow (.param 1) (.param 2)),
  .accepts .bool (.param 1)], .param 2⟩

private def previous (s : Scheme) : Bool :=
  LexicalWitness.verifies s (LexicalWitness.proposal s) ||
  LexicalWitness.verifies s (LexicalWitness.guidedProposal s) ||
  LexicalWitness.verifies s (LexicalWitness.backwardsProposal s) ||
  LexicalWitness.verifies s (LexicalWitness.sourceOrderProposal s)

theorem previous_candidates_miss : previous packet = false := rfl

private def concrete (p : Polarity) (i : Fin 4) : Ty Empty p :=
  if i.val=0 then .arrow .bool .int else
  if i.val=1 then .bool else
  if i.val=2 then .int else .any

private theorem well_formed : Intro.Compatible concrete := by
  intro i c k q h
  by_cases first : i.val=0
  · simp [concrete,first] at h ⊢
    exact PolarView.demandView_guarantees (.arrow .bool .int : MonoTy) c k q h
  · by_cases second : i.val=1
    · simp [concrete,second] at h ⊢
      exact PolarView.demandView_guarantees (.bool : MonoTy) c k q h
    · by_cases third : i.val=2
      · simp [concrete,third] at h ⊢
        exact PolarView.demandView_guarantees (.int : MonoTy) c k q h
      · simp [concrete,first,second,third] at h ⊢
        exact Intro.anyCompatible i c k q h

theorem finite_witness_exists : packet.Instance .int :=
  LexicalWitness.checked_instance packet concrete well_formed rfl



theorem actual_returns_int_packet :
    Impl.infer projectionCallEnv expression = .ok packet := by
  unfold expression
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase projectionCallEnv rhs rhsScheme rfl]
  rfl

theorem actual_has_int : Typing projectionCallEnv expression .int :=
  (Impl.implemented_returns_are_sound _ _ _ actual_returns_int_packet).2 _ finite_witness_exists

#guard succeeds projectionCallEnv expression
#guard !succeeds projectionCallEnv (.letE rhs (.app (.var 0) count))

end Yulang.Goal.MissedWitnessC707
