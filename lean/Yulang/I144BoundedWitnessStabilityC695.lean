import Yulang.I144BoundedWitnessCheckerC695
import Yulang.I144ConcreteFiniteStabilityC695

namespace Yulang.I144.C695.Bounded
open C694 (Search Closed Output SourceCert armEnv)
open C694.Search (lift_proper pure_proper bind_proper choose_proper)
open C693.GroundSchema (schema)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)

theorem verify_finite (ds : Declarations Empty) (cut : Nat) (pool : List Closed)
    (env : List Output) (t : Resolved s) : (verify ds cut pool env t).Proper := by
  induction t generalizing env with
  | var j => exact lift_proper _
  | lit b => rw [verify]; apply pure_proper
  | emptyRecord => rw [verify]; apply pure_proper
  | lam b ih =>
    rw [verify]
    apply bind_proper _ _ (choose_proper _)
    intro c
    apply bind_proper _ _ (ih _)
    intro typed
    apply pure_proper
  | app a b xa xb
  | pair a b xa xb
  | record l a b xa xb =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | letE a b xa xb =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    apply pure_proper
  | branch g a b xg xa xb =>
    rw [verify]
    apply bind_proper _ _ (xg _)
    intro tg
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | variant l a xa =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro ta
    exact lift_proper _
  | request op a xa =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro tx
    apply C694.request_search_finite
  | handler p op a b c xa xb xc =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    split
    · exact lift_proper _
    · split
      · split
        · apply bind_proper _ _ (Concrete.collect_finite _ _ _ _ _ fun l => xc _)
          intro batch
          apply pure_proper
        · apply bind_proper _ _ (xc _)
          intro arm
          apply pure_proper
      · exact lift_proper _
  | fst a xa | snd a xa | field _ a xa =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro typed
    exact lift_proper _
  | boundary _ _ _ => exact lift_proper _

theorem builtin_finite (cut : Nat) (guided : Bool) (i : Input s) : (builtin cut guided i).Proper := by
  unfold builtin
  apply bind_proper _ _ (verify_finite _ _ _ _ _)
  intro value
  cases value
  apply pure_proper

theorem probe_stabilizes (cut : Nat) (guided : Bool) (i : Input s) :
    ∃ c, Search.ready (probe cut c guided i) ∧
      ∀ d, probe cut (c+d) guided i = Search.shift d (probe cut c guided i) :=
  Search.final_tail _ (builtin_finite cut guided i).1 (builtin_finite cut guided i).2

theorem success_persists (cut credit more : Nat) (guided : Bool) (i : Input s)
    (w : C694.Positive i) (h : (probe cut credit guided i).2 = some w) :
    probe cut (credit+more) guided i = ((probe cut credit guided i).1+more,some w) :=
  Search.first_success_persists _ (builtin_finite cut guided i).1 credit more w h

theorem exhausted_catalogue_stays_empty (cut credit more : Nat) (guided : Bool) (i : Input s)
    (absent : (probe cut credit guided i).2 = none) (spare : 0 < (probe cut credit guided i).1) :
    probe cut (credit+more) guided i = ((probe cut credit guided i).1+more,none) := by
  have h := Search.first_stable _ (builtin_finite cut guided i).1 credit more (Or.inl spare)
  change ((builtin cut guided i).first credit).2 = none at absent
  simpa only [probe,Search.shift,absent] using h

end Yulang.I144.C695.Bounded
