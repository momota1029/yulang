import Yulang.GeneralDeclarativeI65I74G17LiteralEpisode531
import Yulang.GeneralDeclarativeI65I74G17Goal531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open GeneralDeclarativeI65 (Origin)
open PendingAssociated434 (OriginalPendingWhere434 R17)

private def childSide531 {s q} (o : OriginalPendingWhere434 s q) :=
  inputSite531 q (literalChildInput531 o)

private def outputSide531 {s q} (o : OriginalPendingWhere434 s q) :=
  outputSite531 o.parent o.out

private def childDone531 {s q} (o : OriginalPendingWhere434 s q) :=
  originalChildCompletionSite531 o

private def authoredSide531 {s q} (o : OriginalPendingWhere434 s q) :=
  independentParentSeedSite531 o

/-- The three C434 rules are each indexed by their physical source
sites. The separate authored parent's input does not supply the child
head through an assertion of equal raw slot or tag. -/
def literalOriginalArc531 {s q} (o : OriginalPendingWhere434 s q)
    (start next : PhysicalSite531) : Prop :=
  (start = childSide531 o ∧ next = outputSide531 o) ∨
  (start = outputSide531 o ∧ next = childDone531 o) ∨
  (start = childDone531 o ∧ next = childSide531 o)

def noNewPermission531 {s : State} : PortAuthority531 s := fun _ _ => False

private theorem actual_child_issuer_differs_from_the_real_parent_seed531 {s q}
    (o : OriginalPendingWhere434 s q) : q.occurrence ≠ o.episode.seed.issuer := by
  intro eq
  have sizes := congrArg List.length (o.childOrdinal.symm.trans (eq.trans o.sourcePath.symm))
  simp at sizes

private theorem childSite_has_no_authored_origin_in_the_same_literal_scope531 {s q}
    (o : OriginalPendingWhere434 s q) :
    ¬ Nonempty (AuthoredHeadReceipt531 s (childSide531 o)) := by
  rintro ⟨a⟩
  have atOrigin := a.origAt
  change s.core.origins[0]? = some a.source at atOrigin
  rw [o.episode.onlySeed] at atOrigin
  have seed : o.episode.seed = a.source := Option.some.inj atOrigin
  exact actual_child_issuer_differs_from_the_real_parent_seed531 o
    ((a.atIssuer.symm.trans (congrArg Origin.issuer seed.symm)))

private theorem four_literal_cells_are_distinct531 {s q} (o : OriginalPendingWhere434 s q) :
    childSide531 o ≠ outputSide531 o ∧ childSide531 o ≠ childDone531 o ∧
    childSide531 o ≠ authoredSide531 o ∧ outputSide531 o ≠ childDone531 o ∧
    outputSide531 o ≠ authoredSide531 o ∧ childDone531 o ≠ authoredSide531 o := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro eq; cases congrArg PhysicalSite531.kind eq
  · intro eq; cases congrArg PhysicalSite531.kind eq
  · exact fun eq => actual_child_issuer_differs_from_the_real_parent_seed531 o
      (congrArg PhysicalSite531.occurrence eq)
  · intro eq; cases congrArg PhysicalSite531.kind eq
  · intro eq; cases congrArg PhysicalSite531.kind eq
  · intro eq; cases congrArg PhysicalSite531.kind eq

private theorem actual_C434_cell_index531 {s q} (o : OriginalPendingWhere434 s q)
    {i : Nat} {c : Cell531} (atC : (literalEpisodeTape531 o).cells[i]? = some c) :
    (i = 0 ∧ c = ⟨childSide531 o,.structural⟩) ∨
    (i = 1 ∧ c = ⟨outputSide531 o,.unfinished⟩) ∨
    (i = 2 ∧ c = ⟨childDone531 o,.structural⟩) ∨
    (i = 3 ∧ c = ⟨authoredSide531 o,.authored⟩) := by
  have hi : i < 4 := (List.getElem?_eq_some_iff.mp atC).1
  have possible : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases possible with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj atC).symm⟩
  · exact .inr (.inl ⟨rfl,(Option.some.inj atC).symm⟩)
  · exact .inr (.inr (.inl ⟨rfl,(Option.some.inj atC).symm⟩))
  · exact .inr (.inr (.inr ⟨rfl,(Option.some.inj atC).symm⟩))

/-- Nonvacuity and all exact finite-supply obligations from the actual
accepted old source, not assembled from the proposed G17 report. -/
def complete_original_C434_scope531 {s q} (o : OriginalPendingWhere434 s q)
    (safe : ¬ RootCycle s q) :
    OriginalSupportScope531 R17.named426 (liftState s) q noNewPermission531 (literalOriginalArc531 o) where
  w := literalEpisodeTape531 o
  root := 0
  argument := literalChildInput531 o
  address := ⟨⟨childSide531 o,.structural⟩,rfl,rfl⟩
  authored := by
    intro i c atC
    rcases actual_C434_cell_index531 o atC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · constructor
      · intro wrong
        cases wrong
      · intro a
        exact (childSite_has_no_authored_origin_in_the_same_literal_scope531 o a).elim
    · constructor
      · intro wrong
        cases wrong
      · rintro ⟨a⟩
        cases a.flavor
    · constructor
      · intro wrong
        cases wrong
      · rintro ⟨a⟩
        cases a.flavor
    · exact ⟨fun _ => same_original_parent_seed_is_an_authored_typed_receipt531 o,fun _ => rfl⟩
  completed := by
    intro i c atC
    have no : ¬ Nonempty (CompletedHeadReceipt531 R17.named426 (liftState s) noNewPermission531 c.site) :=
      fun ⟨a⟩ => a.allowed
    refine ⟨?_,fun a => (no a).elim⟩
    intro bad
    rcases actual_C434_cell_index531 o atC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases bad
  incomplete := by
    intro i c atC got
    rcases actual_C434_cell_index531 o atC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · cases got
    · exact ⟨actualLiteralUnfinished531 o safe⟩
    · cases got
    · cases got
  arcs := by
    intro i j c d hc hd
    obtain ⟨co,cd,cs,od,os,ds⟩ := four_literal_cells_are_distinct531 o
    have oc := Ne.symm co
    have dc := Ne.symm cd
    have sc := Ne.symm cs
    have do' := Ne.symm od
    have so := Ne.symm os
    have sd := Ne.symm ds
    change (i,j) ∈ [(0,1),(1,2),(2,0)] ↔ literalOriginalArc531 o c.site d.site
    rcases actual_C434_cell_index531 o hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases actual_C434_cell_index531 o hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp_all [literalOriginalArc531]

def complete_original_singleton_argument_scope531 {s q}
    (o : OriginalPendingWhere434 s q) (safe : ¬ RootCycle s q) :
    PhysicalArgumentScopes531 R17.named426 (liftState s) q noNewPermission531 (literalOriginalArc531 o) where
  scope _ := complete_original_C434_scope531 o safe
  exactOrdinal := by
    intro i
    apply Fin.eq_of_val_eq
    have length : q.demand.arguments.length = 1 := congrArg List.length o.episode.targetArg
    have bound : i.val < 1 := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq length)
    change 0 = i.val
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)).symm

theorem original_C434_is_a_nonempty_complete_argument_scope531 {s q}
    (o : OriginalPendingWhere434 s q) (safe : ¬ RootCycle s q) :
    Nonempty (PhysicalArgumentScopes531 R17.named426 (liftState s) q noNewPermission531 (literalOriginalArc531 o)) :=
  ⟨complete_original_singleton_argument_scope531 o safe⟩

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
