import Yulang.I144MixedGroundControlsC694

namespace Yulang.I144.C694.Policy
open C693.GroundSchema (schema)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Search (lift_proper pure_proper bind_proper choose_proper assignments_proper)

theorem verify_with_proper (ds : Declarations Empty) (policy : ReifiedPolicy ds s) (cut : Nat) (pool : List Closed)
    (env : List Output) (t : Resolved s) : (verifyWith ds policy cut pool env t).Proper := by
  induction t generalizing env with
  | var j => exact lift_proper _
  | lit b => rw [verifyWith]; apply pure_proper
  | emptyRecord => rw [verifyWith]; apply pure_proper
  | lam b ih =>
    rw [verifyWith]
    apply bind_proper _ _ (choose_proper _)
    intro c
    apply bind_proper _ _ (ih _)
    intro typed
    apply pure_proper
  | app a b xa xb
  | pair a b xa xb
  | record l a b xa xb =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | letE a b xa xb =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    apply pure_proper
  | branch g a b xg xa xb =>
    rw [verifyWith]
    apply bind_proper _ _ (xg _)
    intro tg
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    exact lift_proper _
  | variant l a xa =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro ta
    exact lift_proper _
  | request op a xa =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro tx
    apply request_search_finite
  | handler p op a b c xa xb xc =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro tx
    apply bind_proper _ _ (xb _)
    intro ty
    split
    · exact lift_proper _
    · split
      · apply bind_proper _ _ (lift_proper _)
        intro rep
        apply bind_proper _ _ (xc _)
        intro first
        exact lift_proper _
      · exact lift_proper _
  | fst a xa | snd a xa | field _ a xa =>
    rw [verifyWith]
    apply bind_proper _ _ (xa _)
    intro typed
    exact lift_proper _
  | boundary _ _ _ => exact lift_proper _

theorem builtin_with_proper (cut : Nat) (i : Input s) (policy : ReifiedPolicy i.declarations s) : (builtinWith cut i policy).Proper := by
  unfold builtinWith
  apply bind_proper _ _ (verify_with_proper _ _ _ _ _ _)
  intro value
  cases value
  apply pure_proper

theorem policy_stabilizes_at_finite_credit (cut : Nat) (i : Input s)
    (policy : ReifiedPolicy i.declarations s) :
    ∃ c, Search.ready (runWith cut c i policy) ∧
      ∀ d, runWith cut (c+d) i policy = Search.shift d (runWith cut c i policy) :=
  Search.final_tail _ (builtin_with_proper cut i policy).1 (builtin_with_proper cut i policy).2

theorem mixed_stabilizes (cut : Nat) (i : Input s) :
    ∃ c, Search.ready (Mixed.probe cut c i) ∧
      ∀ d, Mixed.probe cut (c+d) i = Search.shift d (Mixed.probe cut c i) :=
  policy_stabilizes_at_finite_credit cut i Mixed.reifyMixed

end Yulang.I144.C694.Policy
