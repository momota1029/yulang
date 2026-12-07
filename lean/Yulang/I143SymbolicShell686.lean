import Yulang.I143RootExtrema686

namespace Yulang.I143.C686.SymbolicShell
open Common (Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E O atStep probe_eq)
open C685.HeadDecision (without)
open RowObservation (inAt outGap)

structure Requirements (D : T) (I R : Row) : Prop where
  roles : without D = false
  input : ∀ p, inAt D p → I p
  output : ∀ p, outGap D p → ¬ R p

private theorem topArg (e : E) (r k : Nat) : atStep r (e.types k) .top := by
  cases r with
  | zero => trivial
  | succ r =>
    intro p o h
    rw [probe_eq] at h
    cases o <;> first | exact CommonFinite.probeAt_trivial _ _ | contradiction

theorem exact (D : T) (I R : Row) (r : Nat) :
    ProducerLeAt rowLe r (.arrow .top I .bottom R) D ↔ Requirements D I R := by
  constructor
  · intro cmp
    have probe := (producerLeAt_iff_probe _ _ _).mp cmp
    let rowEnv : E := ⟨fun _ => .top,fun _ => []⟩
    refine ⟨?_,(RowObservation.in_condition D I).mp ?_,(RowObservation.out_condition D R).mp ?_⟩
    · cases status : without D
      · rfl
      · have yes := (C685.HeadDecision.test_without D r 0).mpr status
        have fail := probe (C685.HeadDecision.roleEnv D) (.role 0) yes
        rw [probe_eq] at fail
        exact False.elim (C685.HeadDecision.no_arrow_here D 0 fail)
    · intro a h
      have allowed := probe rowEnv (.arrowInputRow a) ((RowObservation.in_probe D rowEnv r a).mpr h)
      rw [probe_eq] at allowed
      exact allowed
    · intro a h
      have allowed := probe rowEnv (.arrowOutputRow a) ((RowObservation.out_probe D rowEnv r a).mpr h)
      rw [probe_eq] at allowed
      exact allowed
  · intro known
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    cases o with
    | trivial => exact CommonFinite.probeAt_trivial _ _
    | role k =>
      rw [probe_eq]
      exact C685.HeadDecision.role_needs_arrow D e r k known.roles h
    | arrowArgument k =>
      rw [probe_eq]
      exact topArg e r k
    | arrowResult p =>
      rw [probe_eq]
      have b := CommonFinite.probeAt_bottom (leRow := rowLe) (env := e) r p
      rw [probe_eq] at b
      exact b
    | arrowInputRow a =>
      rw [probe_eq]
      exact ((RowObservation.in_condition D I).mpr known.input) a
        ((RowObservation.in_probe D e r a).mp h)
    | arrowOutputRow a =>
      rw [probe_eq]
      exact ((RowObservation.out_condition D R).mpr known.output) a
        ((RowObservation.out_probe D e r a).mp h)
    | _ =>
      all_goals
        have impossible := C685.HeadDecision.ordinary_requires D e r _ (by trivial) h
        simp [known.roles] at impossible

end Yulang.I143.C686.SymbolicShell
