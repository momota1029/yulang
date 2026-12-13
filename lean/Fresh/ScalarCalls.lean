import Fresh.ScalarCompact
import Fresh.ScalarTwoPassCost

/-! A scalar expression followed by any number of unary applications.
    The list for f (g x) is [g,f]. Only x needs the previous environment.
    Every subsequent operation can reuse the destination of the binding. -/
namespace Fresh.Mono.Calls
open Fresh.Effect.Branch.Regular.Nested.Args
open Source
open Link Link.Rec Fresh.Interval Defaults

structure Expr where
  base : Term
  calls : List Nat

inductive Body where
  | result (e : Expr)
  | bind (name : Nat) (e : Expr) (next : Body)

def tail (x : Nat) (k : Uses []) : List Nat → Uses []
  | [] => k
  | f :: fs => .invoke x f (.var x) (tail x k fs)

def putExpr (x : Nat) (e : Expr) (k : Uses []) : Uses [] :=
  match e.calls with
  | [] => .letVal x e.base k
  | f :: fs => .invoke x f e.base (tail x k fs)

def lower : Body → Uses []
  | .result e => putExpr 0 e (.result 0)
  | .bind x e b => putExpr x e (lower b)

abbrev Accept := Nat → Signature → Prop

def Flow (a : Accept) : List Nat → Scalar → Scalar → Prop
  | [], u, v => u = v
  | f :: fs, u, v => ∃ w, a f ⟨u,w⟩ ∧ Flow a fs w v

def Expr.Types (e : Expr) (a : Accept) (env : Local.Env) (v : Scalar) :=
  ∃ u, Local.check env e.base = some u ∧ Flow a e.calls u v

def Types (a : Accept) (env : Local.Env) : Body → Scalar → Prop
  | .result e, v => e.Types a env v
  | .bind x e b, v => ∃ u, e.Types a env u ∧ Types a (save env x u) b v

def Checks (a : Accept) (env : Local.Env) (k : Uses []) (v : Scalar) :=
  ∃ r : Route, (∀ d ∈ r, a d.1 d.2) ∧ Local.run env k r = some v

theorem step (a env x f t k v) :
    Checks a env (.invoke x f t k) v ↔
      ∃ u w, Local.check env t = some u ∧ a f ⟨u,w⟩ ∧ Checks a (save env x w) k v := by
  constructor
  · rintro ⟨r,all,h⟩
    obtain _ | ⟨⟨i,⟨u,w⟩⟩,r⟩ := r
    · contradiction
    rw [Local.run] at h
    split at h
    next eq =>
      obtain ⟨rfl,check⟩ := eq
      exact ⟨u,w,check,all _ (.head _),r,fun d m => all d (.tail _ m),h⟩
    contradiction
  · rintro ⟨u,w,h,ok,r,more,endOk⟩
    refine ⟨(f,⟨u,w⟩)::r,List.forall_mem_cons.mpr ⟨ok,more⟩,?_⟩
    simpa [Local.run,h] using endOk

theorem saved {α} (env : Row α) x u : save env x u x = some u := by
  simp [save,overlay,single]

theorem overwrite {α} (env : Row α) x u v : save (save env x u) x v = save env x v := by
  funext i
  by_cases h : x = i <;> simp [save,overlay,single,h]

theorem tail_exact (a env x k fs u v) :
    Checks a (save env x u) (tail x k fs) v ↔
      ∃ w, Flow a fs u w ∧ Checks a (save env x w) k v := by
  induction fs generalizing u with
  | nil => simp [tail,Flow]
  | cons f fs ih =>
    simp only [tail,step,Local.check,saved,Option.some.injEq,overwrite,ih,Flow]
    exact ⟨fun ⟨_,d,rfl,h,w,q,z⟩ => ⟨w,⟨d,h,q⟩,z⟩,
      fun ⟨w,⟨d,h,q⟩,z⟩ => ⟨_,d,rfl,h,w,q,z⟩⟩

theorem put_exact (a env x e k v) :
    Checks a env (putExpr x e k) v ↔
      ∃ w, e.Types a env w ∧ Checks a (save env x w) k v := by
  obtain ⟨t,_|⟨f,fs⟩⟩ := e
  · simp only [putExpr,Expr.Types,Flow,Checks,Local.run,Option.bind_eq_some_iff]
    exact ⟨fun ⟨r,p,w,h,q⟩ => ⟨w,⟨w,h,rfl⟩,r,p,q⟩,
      fun ⟨_,⟨w,h,rfl⟩,r,p,q⟩ => ⟨r,p,w,h,q⟩⟩
  · simp only [putExpr,step,tail_exact,Expr.Types,Flow]
    exact ⟨fun ⟨u,d,h,p,w,q,z⟩ => ⟨w,⟨u,h,d,p,q⟩,z⟩,
      fun ⟨w,⟨u,h,d,p,q⟩,z⟩ => ⟨u,d,h,p,w,q,z⟩⟩

theorem exact (a env b v) : Checks a env (lower b) v ↔ Types a env b v := by
  induction b generalizing env with
  | result e =>
    have endOk (env : Local.Env) : Checks a env (.result 0) v ↔ env 0 = some v := by
      exact ⟨fun ⟨r,_,h⟩ => by cases r <;> first | exact h | contradiction,
        fun h => ⟨[],by simp,h⟩⟩
    simp [lower,put_exact,endOk,saved,Types]
  | bind _ _ _ ih => simp only [lower,put_exact,Types,ih]

end Fresh.Mono.Calls
