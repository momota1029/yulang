import Fresh.ScalarCallsCompile

/-! Evaluate nested calls without temporary bindings in the source.
    All invocations use the same recursion depth budget independently. -/
namespace Fresh.Mono.Calls
open Fresh.Effect.Branch.Regular.Nested.Args
open Source
open Link Link.Rec Fresh.Interval Defaults

abbrev Impl := Nat → Value → Outcome Value

def send (f : Impl) : List Nat → Value → Outcome Value
  | [], v => .ok v
  | i :: rest, v => (f i v).bind (send f rest)

def eval (f : Impl) (s : Store) (e : Expr) : Outcome Value :=
  match e.base.run s with
  | some v => send f e.calls v
  | none => .stuck

def run (f : Impl) (s : Store) : Body → Outcome Value
  | .result e => eval f s e
  | .bind x e b => (eval f s e).bind fun w => run f (set s x w) b

abbrev ResultTree := Tree (Option Returned)

def resume (k : Value → ResultTree) : Outcome Value → ResultTree
  | .ok v => k v
  | .stuck => .fail
  | .timeout => .done none

theorem tail_run (f : Impl) (env s x k fs u) :
    (tail x k fs).run f env (Poly.frame (set s x u)) =
      resume (fun w => k.run f env (Poly.frame (set s x w))) (send f fs u) := by
  induction fs generalizing u with
  | nil => rfl
  | cons i fs ih =>
    have h : set s x u x = some u := saved s x u
    simp only [tail,Uses.run,store_frame,Term.run,h,Tree.lift,Tree.bind,send]
    cases hx : f i u with
    | stuck | timeout => rfl
    | ok w =>
      have e : set (set s x u) x w = set s x w := overwrite s x u w
      simp only [← frame_set,e,Outcome.bind,ih]

theorem put_run (f env s x e k) :
    (putExpr x e k).run f env (Poly.frame s) =
      resume (fun w => k.run f env (Poly.frame (set s x w))) (eval f s e) := by
  obtain ⟨t,_|⟨i,fs⟩⟩ := e
  · cases h : t.run s <;> simp only [putExpr,Uses.run,store_frame,h,Tree.lift,Tree.bind,
      eval,send,resume,frame_set]
  · cases h : t.run s with
    | none => simp [putExpr,Uses.run,store_frame,h,Tree.lift,Tree.bind,eval,resume]
    | some v =>
      simp only [putExpr,Uses.run,store_frame,h,Tree.lift,Tree.bind,eval,send]
      cases f i v with
      | stuck | timeout => rfl
      | ok w =>
        simp only [← frame_set,Outcome.bind,tail_run]

theorem lower_run (f env s b) :
    (lower b).run f env (Poly.frame s) = observe (run f s b) := by
  induction b generalizing s with
  | result e =>
    rw [lower,put_run,run]
    cases eval f s e with
    | stuck | timeout => rfl
    | ok w =>
      have h : set s 0 w 0 = some w := saved s 0 w
      simp [resume,Uses.run,Poly.frame,h,Tree.lift,observe]
  | bind i e b ih =>
    rw [lower,put_run,run]
    cases eval f s e with
    | stuck | timeout => rfl
    | ok w => exact ih _

theorem execute {ds s b p} (out : compile ds s b = some p)
    {plan} (res : Scc.Online.Resolves ds.group [] ds.group.dots plan) (depth) :
    p.run depth = run (ds.implementation plan depth) s b ∧
      (p.run depth).Safe p.output.Accepts := by
  rw [compile,Compact.compile_eq] at out
  obtain ⟨r,mem,_⟩ := fast_witness out
  have eq := fast_execution out mem depth
  rw [Rec.Module.infer,Link.Block.pruned_eq] at mem
  have h : Scc.Online.Resolves ds.group [] ds.group.dots r.group.plan :=
    Link.Block.resolved mem
  change observe (p.run depth) =
    (lower b).run (ds.implementation r.group.plan depth) s (Poly.frame s) at eq
  rw [h.unique res,lower_run] at eq
  refine ⟨?_,fast_safe out depth⟩
  generalize p.run depth = v at eq ⊢
  generalize run (ds.implementation plan depth) s b = w at eq ⊢
  cases v <;> cases w <;> simp_all [observe]

end Fresh.Mono.Calls
