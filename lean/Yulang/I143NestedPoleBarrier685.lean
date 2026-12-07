import Yulang.I143HandlerExact685

namespace Yulang.I143.C685.NestedPoleBarrier
open Common (Row Ty rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E O)
open C681.Rectangles (T branches)
open C681.RankPackets (outputs branchUnion)
open C681.ResultView (view)
open Yulang.I143.C684

/-- Swap only the two value children of outer arrows. The ordinary branch
list then coincides with the result branch list, without changing rows. -/
def swapChildren : T → T
  | .arrow a ri b ro => .arrow b ri a ro
  | .union a b => .union (swapChildren a) (swapChildren b)
  | .inter a b => .inter (swapChildren a) (swapChildren b)
  | .mask l a => .mask l (swapChildren a)
  | t => t

theorem empty_swap (t : T) (ok : EmptyRows.Empty t) : EmptyRows.Empty (swapChildren t) := by
  induction t <;> simp_all [swapChildren,EmptyRows.Empty,and_comm]

theorem branches_swap (t : T) : branches (swapChildren t) = outputs t := by
  induction t <;> simp_all [swapChildren,branches,outputs]

theorem output_empty (t : T) (ok : EmptyRows.Empty t) :
    ∀ C ∈ outputs t, ∀ b ∈ C, EmptyRows.Empty b := by
  rw [← branches_swap]
  exact EmptyRows.branch_empty _ (empty_swap t ok)

private theorem union_empty (C : List T) (ok : ∀ t ∈ C, EmptyRows.Empty t) :
    EmptyRows.Empty (branchUnion C) := by
  induction C with
  | nil => trivial
  | cons t C ih =>
    exact ⟨ok t List.mem_cons_self,ih (fun q h => ok q (List.mem_cons_of_mem _ h))⟩

theorem view_empty (t : T) (ok : EmptyRows.Empty t) : EmptyRows.Empty (view t) := by
  unfold view
  apply EmptyRows.meet_empty
  intro s mem
  obtain ⟨C,known,rfl⟩ := List.mem_map.mp mem
  exact union_empty C (output_empty t ok C known)

theorem result_equivalence (r : Nat) (Q A B : T) (ri ro : Row)
    (left : ProducerLeAt rowLe r Q (.arrow A ri B ro))
    (right : ProducerLeAt rowLe r (.arrow A ri B ro) Q) :
    ProducerLeAt rowLe r (view Q) B ∧ ProducerLeAt rowLe r B (view Q) := by
  have leftAt := (producerLeAt_iff_probe _ _ _).mp left
  have out : ∀ e o, CommonFinite.ProbeAt rowLe r e B o →
      CommonFinite.ProbeAt rowLe r e Q (.arrowResult o) := by
    intro e o h
    apply leftAt e _
    cases r <;> exact h
  have ⟨nonempty,leftRes⟩ := (C681.ResultView.result_order Q B r).mp out
  refine ⟨leftRes,?_⟩
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  have derived := (producerLeAt_iff_probe _ _ _).mp right e (.arrowResult o)
    ((C681.ResultView.probe Q r e o).mpr ⟨nonempty,h⟩)
  cases r <;> exact derived

theorem no_empty_response (Q : T) (ok : EmptyRows.Empty Q) :
    ¬ (ProducerLeAt rowLe 1 Q (Common.observeTy 3 HandlerExact.response.bound) ∧
       ProducerLeAt rowLe 1 (Common.observeTy 3 HandlerExact.response.bound) Q) := by
  rintro ⟨left,right⟩
  exact EmptyRows.nonrepresentable (view Q) (view_empty Q ok)
    (result_equivalence 1 Q _ (Common.observeTy 2 RankOne.candidate) _ _ left right)

theorem no_closed_response (t : Core.PresenceGeneration.TyTerm Empty) :
    ¬ Common.Equivalent (ClosedDepth.denote t) HandlerExact.response.bound := by
  intro eq
  have empty := TermBoundary.observed_empty Empty.elim (fun x => x.elim) (fun x => x.elim) t 3
  exact no_empty_response (Common.observeTy 3 (ClosedDepth.denote t)) empty ⟨eq.1 3 1,eq.2 3 1⟩

end Yulang.I143.C685.NestedPoleBarrier
