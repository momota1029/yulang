import Yulang.I146BatchLookaheadC700

/-! Isolate the actual lexical step, without simplifying the recursive
evaluator at the opaque body. This protects the eager proof from
normalizing the entire guarded traversal. -/
namespace Yulang.I146.C701.Eager

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C699.Local.Higher (State Val ClosePolicy onlyLocalProgress)
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify)
open Yulang.I144.C693.GenericFamily (pureValue)

def finishSaved (ds : Declarations Empty) (p : ClosePolicy n) (fuel : Nat)
    (stored : Val n s) (st : State n) : State n :=
  match stored with
  | .code _ => st
  | .closure .. =>
    match reify ds p fuel stored st with
    | some (_,changed) =>
      if onlyLocalProgress st changed then changed else st
    | none => st

theorem lexical_eager_composes (ds : Declarations Empty) (p : ClosePolicy n) (fuel : Nat)
    (env : List (Val n s)) (start : State n) (rhs body : Resolved s) (value : pureValue rhs = true) :
    evaluate ds p (fuel+1) env (.letE rhs body) start =
      (evaluate ds p fuel env rhs start).bind (fun got =>
        match got with
        | (stored,next) => evaluate ds p fuel (stored::env) body (finishSaved ds p fuel stored next)) := by
  have no : ¬ ((!pureValue rhs) = true) := by simp [value]
  exact (evaluate.eq_6 ds p env start fuel rhs body).trans (ite_eq_right no)

theorem lexical_eager_reruns_with_the_actual_binding (ds : Declarations Empty) (p : ClosePolicy n)
    (fuel : Nat) (env : List (Val n s)) (initial saved final : State n) (rhs body : Resolved s)
    (v : Val n s) (value : pureValue rhs = true) (step : evaluate ds p fuel env rhs initial = some (v,saved))
    (ready : finishSaved ds p fuel v saved = final) :
    evaluate ds p (fuel+1) env (.letE rhs body) initial =
      evaluate ds p fuel (v::env) body final := by
  rw [lexical_eager_composes ds p fuel env initial rhs body value,step]
  exact congrArg (evaluate ds p fuel (v::env) body) ready

end Yulang.I146.C701.Eager
