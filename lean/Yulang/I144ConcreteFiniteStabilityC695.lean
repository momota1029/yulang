import Yulang.I144ResidualCheckedWitnessC695

namespace Yulang.I144.C695.Concrete
open C694 (Search Closed Output SourceCert armEnv)
open C694.Search (lift_proper pure_proper bind_proper choose_proper)
open C693.GroundSchema (schema)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)

theorem collect_finite {ds : Declarations Empty} {env : List Output}
    (d : Declaration Empty) (input : Output) (arm : Resolved s)
    (sem : ∀ l, Search (SourceCert (schema ds) (armEnv env input d l) arm))
    (samples : List (Fin d.locals → Closed)) (all : ∀ l, (sem l).Proper) :
    (collect d input arm sem samples).Proper := by
  induction samples with
  | nil => rw [collect]; apply pure_proper
  | cons l ls ih =>
    rw [collect]
    apply bind_proper _ _ (all l)
    intro a
    apply bind_proper _ _ ih
    intro batch
    apply pure_proper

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
      · apply bind_proper _ _ (lift_proper _)
        intro rep
        apply bind_proper _ _ (collect_finite _ _ _ _ _ fun l => xc _)
        intro batch
        apply pure_proper
      · exact lift_proper _
  | fst a xa | snd a xa | field _ a xa =>
    rw [verify]
    apply bind_proper _ _ (xa _)
    intro typed
    exact lift_proper _
  | boundary _ _ _ => exact lift_proper _

theorem builtin_finite (cut : Nat) (i : Input s) : (builtin cut i).Proper := by
  unfold builtin
  apply bind_proper _ _ (verify_finite _ _ _ _ _)
  intro value
  cases value
  apply pure_proper

theorem probe_stabilizes (cut : Nat) (i : Input s) :
    ∃ c, Search.ready (probe cut c i) ∧
      ∀ d, probe cut (c+d) i = Search.shift d (probe cut c i) :=
  Search.final_tail _ (builtin_finite cut i).1 (builtin_finite cut i).2

end Yulang.I144.C695.Concrete
