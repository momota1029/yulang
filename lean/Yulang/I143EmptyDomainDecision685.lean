import Yulang.I143HeadDecision685

namespace Yulang.I143.C685.EmptyDomainDecision
open Common (Row rowLe rowEmpty)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E O probe_eq)
open HeadDecision (without onlyArrow)
open C681.Rectangles (T branches accepts branchHolds)
open RowSeparator (inner)
open ArrowShape (rowAll)

def acceptsDomain (D : T) : Bool := !without D && !onlyArrow D

theorem exact (D : T) (ok : EmptyRows.Empty D) (d r : Nat) :
    ProducerLeAt rowLe r (Common.observeTy d (inner rowAll)) D ↔ acceptsDomain D = true := by
  have exp : acceptsDomain D = true ↔ without D = false ∧ onlyArrow D = false := by
    unfold acceptsDomain
    cases without D <;> cases onlyArrow D <;> decide
  rw [exp]
  constructor
  · intro cmp
    have compare := (producerLeAt_iff_probe _ _ _).mp cmp
    have no : without D = false := by
      cases status : without D
      · rfl
      · have want := (HeadDecision.test_without D r 0).mpr status
        have fail := compare (HeadDecision.roleEnv D) (.role 0) want
        rw [RowSeparator.inner_obs,probe_eq] at fail
        exact False.elim (HeadDecision.no_arrow_here D 0 fail)
    have noShape : onlyArrow D = false := by
      cases status : onlyArrow D
      · rfl
      · let e : E := ⟨fun _ => .top,fun _ => []⟩
        have want := EmptyRows.output_when_shape D ok r e ((HeadDecision.shape D e r).mpr status)
        have fail := compare e (.arrowOutputRow rowEmpty) want
        rw [RowSeparator.inner_obs,probe_eq] at fail
        exact False.elim (fail (0,[]) trivial)
    exact ⟨no,noShape⟩
  · rintro ⟨no,noShape⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    have arrows (o : O) (is : EmptyRows.arrowTest o) (h : ProbeAt rowLe r e D o) : False := by
      have required := HeadDecision.arrow_requires D e r o is h
      rw [noShape] at required
      contradiction
    have rest (o : O) (is : HeadDecision.ordinary o) (h : ProbeAt rowLe r e D o) : False := by
      have required := HeadDecision.ordinary_requires D e r o is h
      rw [no] at required
      contradiction
    cases o with
    | trivial => exact CommonFinite.probeAt_trivial _ _
    | role k =>
      rw [RowSeparator.inner_obs,probe_eq]
      exact HeadDecision.role_needs_arrow D e r k no h
    | _ =>
      all_goals
        first
        | exact False.elim (arrows _ (by trivial) h)
        | exact False.elim (rest _ (by trivial) h)

def decideBranch (Q : T) : Bool := (branches Q).any (fun B => B.all acceptsDomain)

theorem branch_exact (Q : T) (ok : EmptyRows.Empty Q) (d r : Nat) :
    accepts r (Common.observeTy d (inner rowAll)) (branches Q) ↔
      decideBranch Q = true := by
  unfold decideBranch accepts branchHolds
  rw [List.any_eq_true]
  constructor
  · rintro ⟨B,b,yes⟩
    exact ⟨B,b,List.all_eq_true.mpr (fun t mt => (exact t (EmptyRows.branch_empty Q ok B b t mt) d r).mp
      (yes t mt))⟩
  · rintro ⟨B,b,yes⟩
    exact ⟨B,b,fun t mt => (exact t (EmptyRows.branch_empty Q ok B b t mt) d r).mpr
      (List.all_eq_true.mp yes t mt)⟩

end Yulang.I143.C685.EmptyDomainDecision
