import Goal.HigherDemandChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphDomainClosureChecksC712

open GraphRelayChecksC712 (raw rawAnswer succeeds)

def cycle (value : MonoTy) : Scheme :=
  ⟨3,
    [.subtype (.arrow (.param 0) .unit) (.arrow (.param 1) (.param 2)),
     .subtype (.arrow (.param 1) .unit) (.arrow (.param 0) (.param 2)),
     .subtype (.arrow .int .unit) (.arrow (.param 0) (.param 2)),
     .accepts (MonomorphicCtor.liftClosed value) (.param 1)],.param 2⟩

def marked (value : MonoTy) : Scheme :=
  ⟨3,.subtype (.param 0) .int :: (cycle value).bounds,
    .param 2⟩

#guard GraphDomainClosure.active (cycle .int)
#guard !GraphDomainClosure.active (marked .int)
#guard GraphNormalize.decision (cycle .int) == some true
#guard GraphNormalize.decision (cycle .bool) == some false
#guard GraphNormalize.decision (cycle .never) == some true

theorem cycle_has_finite_model : ∃ t, (cycle .int).Instance t :=
  GraphNormalize.yes_has_model _ rfl
theorem mismatched_cycle_has_no_model : ¬ ∃ t, (cycle .bool).Instance t :=
  GraphNormalize.no_has_no_model _ rfl

-- The same fixed-point path is selected for the *real* emitted packet.
-- The earlier 16-pass fallback cannot finish this relay chain.
#guard (raw 20 (.int 10)).any (fun s =>
  (GraphNormalize.view s).any (fun precursor =>
    GraphDomainClosure.active precursor &&
      (GraphNormalize.saturate 16 precursor).any (fun r => (FiniteGraphPacket.check r).isNone)))
#guard (raw 20 (.int 10)).any (fun s => s.parameters == 63 && s.bounds.length == 22)
#guard rawAnswer 20 (.int 10) true
#guard rawAnswer 20 (.bool false) false
#guard succeeds 20 (.int 10)
#guard !succeeds 20 (.bool false)
#guard (raw 21 (.int 10)).any (fun s =>
  s.parameters > 64 && GraphNormalize.decision s == some true)

#print axioms cycle_has_finite_model
#print axioms mismatched_cycle_has_no_model
#print axioms GraphNormalize.settle_exact

end Yulang.Goal.GraphDomainClosureChecksC712
