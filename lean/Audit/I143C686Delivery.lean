import Yulang.I143HandlerComparison686

namespace Yulang.I143.C686.DeliveryAudit
open Common (rowLe rowEmpty)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T)
open C685.ArrowShape (rowAll)
open C685.RankOne (candidate)
open C685.RowSeparator (inner)

def one : Common.Row := fun p => p = (0,[])

theorem proper_nonempty : (∃ p, one p) ∧ ∃ p, ¬ one p :=
  ⟨⟨(0,[]),rfl⟩,⟨(1,[]),by simp [one]⟩⟩

theorem unbounded_input : ProducerLeAt rowLe 2 (.arrow .top rowAll .bottom rowEmpty : T)
    (Common.observeTy 2 candidate) := by
  apply (OutputDelivery.proper 1 1 one proper_nonempty.2 _ ?_).mpr
  · exact ⟨⟨rfl,Common.rowLe_refl _⟩,rfl⟩
  · exact ⟨Common.rowEmpty_le _,trivial,trivial⟩

theorem capped_shape_excludes : ¬ ProducerLeAt rowLe 2 (Common.observeTy 1 (inner rowAll))
      (.arrow .top rowAll .bottom one : T) := by
  intro cmp
  have flag := (ProperOutputCap.exact one proper_nonempty.2 (.arrow .top rowAll .bottom one) 
    ⟨Common.rowLe_refl _,trivial,trivial⟩ 1 2).mp cmp
  contradiction

theorem nonempty_delivery_excluded :
    ¬ ProducerLeAt rowLe 1 (.arrow .top rowAll .bottom one : T) (Common.observeTy 1 candidate) := by
  intro cmp
  have flag := (OutputDelivery.exact 1 1 _).mp cmp
  exact flag.1.2 (0,[]) rfl

end Yulang.I143.C686.DeliveryAudit
#print axioms Yulang.I143.C686.ProperOutputCap.branch_empty
#print axioms Yulang.I143.C686.ProperOutputCap.output_when_shape
#print axioms Yulang.I143.C686.ProperOutputCap.exact
#print axioms Yulang.I143.C686.ProperOutputCap.branch_exact
#print axioms Yulang.I143.C686.OutputDelivery.shell
#print axioms Yulang.I143.C686.OutputDelivery.domains_exact
#print axioms Yulang.I143.C686.OutputDelivery.exact
#print axioms Yulang.I143.C686.OutputDelivery.proper
#print axioms Yulang.I143.C686.OutputDelivery.output_clauses
#print axioms Yulang.I143.C686.HandlerComparison.loose_exact
#print axioms Yulang.I143.C686.HandlerComparison.middle_exact
#print axioms Yulang.I143.C686.HandlerComparison.frozen_exact
#print axioms Yulang.I143.C686.DeliveryAudit.proper_nonempty
#print axioms Yulang.I143.C686.DeliveryAudit.unbounded_input
#print axioms Yulang.I143.C686.DeliveryAudit.capped_shape_excludes
#print axioms Yulang.I143.C686.DeliveryAudit.nonempty_delivery_excluded
