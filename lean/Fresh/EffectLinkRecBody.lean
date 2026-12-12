import Fresh.EffectLinkRecValue

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
/-! A dot evaluates a producer and then applies the selected method
    to that result. The intermediate slot belongs to the caller.
    Only local expressions and parameter types are inputs. -/
inductive Action where
  | ret (arg : Arg)
  | call (target : Nat) (arg : Arg)
  | dot (producer : Nat) (key : String) (slot : Nat) (arg : Arg)

def dotAt (i j : Nat) (key : String) (slot : Nat) (a : Named.Term) : Dot :=
  ⟨⟨i,j,key⟩,a,.var slot⟩

def Action.bounds (i : Nat) (t : Named.Term) : Action → Center.System
  | .ret a => .le (a.term t) (.var i) :: a.bounds t
  | .call _ a | .dot _ _ _ a => a.bounds t

def Action.calls (i : Nat) (t : Named.Term) : Action → List Invoke
  | .call j a => [⟨i,j,a.term t⟩]
  | _ => []

def Action.dots (i : Nat) (t : Named.Term) : Action → List Dot
  | .dot j key slot a => [dotAt i j key slot (a.term t)]
  | _ => []

inductive Body where
  | one (a : Action)
  | ifZero (yes no : Action)

def Body.arms : Body → List Action
  | .one a => [a]
  | .ifZero yes no => [yes,no]

def Body.guard (t : Named.Term) : Body → Center.System
  | .one _ => []
  | .ifZero _ _ => [.le t (.atom .int)]

def Body.select (v : Data) : Body → Outcome Action
  | .one a => .ok a
  | .ifZero yes no => match v with
    | .scalar (.num n) => .ok (if n = 0 then yes else no)
    | _ => .stuck

structure Definitions where
  names : List Nat
  param : Nat → Scc.Parameter
  body : Nat → Body
  captured : List Nat := []
  extra : Nat → Center.System := fun _ => []

namespace Definitions
variable (ds : Definitions)

def group : Group where
  variance := variance
  names := ds.names
  captured := ds.captured
  param := ds.param
  bounds := fun i => ds.extra i ++ (ds.body i).guard (ds.param i).ty ++
    (ds.body i).arms.flatMap (Action.bounds i (ds.param i).ty)
  calls := ds.names.flatMap fun i => (ds.body i).arms.flatMap (Action.calls i (ds.param i).ty)
  dots := ds.names.flatMap fun i => (ds.body i).arms.flatMap (Action.dots i (ds.param i).ty)

theorem selected {i σ v} (arg : Has (Named.eval σ (ds.param i).ty) v)
    (h : Center.Satisfies variance (ds.group.bounds i) σ) :
    ((ds.body i).select v).Safe fun a => a ∈ (ds.body i).arms ∧
      Center.Satisfies variance (a.bounds i (ds.param i).ty) σ := by
  have guard : Center.Satisfies variance ((ds.body i).guard (ds.param i).ty) σ :=
    fun _ e => h _ (List.mem_append_left _ (List.mem_append_right _ e))
  have arm : ((ds.body i).select v).Safe fun a => a ∈ (ds.body i).arms := by
    cases hb : ds.body i with
    | one a => exact List.mem_cons_self
    | ifZero yes no =>
      rw [hb] at guard
      obtain ⟨n,rfl⟩ := Has.number (arg.up (guard _ (.head _)))
      simp only [Body.select,Outcome.Safe,Body.arms]
      split <;> simp
  exact arm.map fun a mem => ⟨mem,fun _ e => h _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a,mem,e⟩))⟩

end Definitions

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
