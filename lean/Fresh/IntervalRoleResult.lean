import Fresh.IntervalOnlineSolver
import Fresh.IntervalMethodUse

/-!
The result of a role method is an open signature. The receiver, local
type parameters, and named associated outputs have different binders.
An associated output remains an ordinary center until evidence supplies
its equality. Local parameter numbers are relative to one occurrence.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (Value Term eval)

inductive Result where
  | self
  | param (index : Nat)
  | assoc (key : Nat)
  | atom (base : Base)
  | any
  | app (name : String) (arg : Result)
  | arr (domain codomain : Result)
  deriving Repr, DecidableEq

abbrev Action := Method.ActionOf Result
abbrev Scopes := Nat → Qualified.Signatures Result

def after (xs : List Nat) := xs.foldr Nat.max 0 + 1

theorem lt_after {x : Nat} {xs} (mem : x ∈ xs) : x < after xs := by
  unfold after
  apply Nat.lt_succ_of_le
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

namespace Result
def int : Result := .atom .int
def str : Result := .atom .str
def bool : Result := .atom .bool

def interpret (receiver : Value) (params outputs : Named.Env) : Result → Value
  | .self => receiver
  | .param k => params k
  | .assoc k => outputs k
  | .atom b => .atom b
  | .any => .any
  | .app k x => .app k (interpret receiver params outputs x)
  | .arr a b => .arr (interpret receiver params outputs a) (interpret receiver params outputs b)

def paramSlot (start k : Nat) := start + 2*k
def assocSlot (start k : Nat) := start + 2*k + 1

def lower (receiver : Term) (start : Nat) : Result → Term
  | .self => receiver
  | .param k => .var (paramSlot start k)
  | .assoc k => .var (assocSlot start k)
  | .atom b => .atom b
  | .any => .any
  | .app k x => .app k (lower receiver start x)
  | .arr a b => .arr (lower receiver start a) (lower receiver start b)

def params : Result → List Nat
  | .param k => [k]
  | .app _ x => x.params
  | .arr a b => a.params ++ b.params
  | _ => []

def outputs : Result → List Nat
  | .assoc k => [k]
  | .app _ x => x.outputs
  | .arr a b => a.outputs ++ b.outputs
  | _ => []

def width (r : Result) := 2 * after (r.params ++ r.outputs)

theorem lower_exact (r : Result) (receiver start σ) :
    eval σ (r.lower receiver start) =
      r.interpret (eval σ receiver) (σ ∘ paramSlot start) (σ ∘ assocSlot start) := by
  induction r <;> simp_all [lower,interpret,eval]

theorem param_range {r : Result} {k} (m : k ∈ r.params) (start) :
    start ≤ paramSlot start k ∧ paramSlot start k < start + r.width := by
  have lt := lt_after (List.mem_append_left r.outputs m)
  unfold paramSlot width
  clear m
  constructor <;> omega

theorem assoc_range {r : Result} {k} (m : k ∈ r.outputs) (start) :
    start ≤ assocSlot start k ∧ assocSlot start k < start + r.width := by
  have lt := lt_after (List.mem_append_right r.params m)
  unfold assocSlot width
  clear m
  constructor <;> omega

theorem separate (start j k) : paramSlot start j ≠ assocSlot start k := by
  unfold paramSlot assocSlot
  omega

theorem congr (r : Result) {x : Value} {p q u v : Named.Env}
    (hp : ∀ k ∈ r.params, p k = q k) (ho : ∀ k ∈ r.outputs, u k = v k) :
    r.interpret x p u = r.interpret x q v := by
  induction r with
  | param k => exact hp k List.mem_cons_self
  | assoc k => exact ho k List.mem_cons_self
  | app k a ih => rw [interpret,interpret,ih hp ho]
  | arr a b ha hb =>
    simp only [params,outputs,List.forall_mem_append] at hp ho
    rw [interpret,interpret,ha hp.1 ho.1,hb hp.2 ho.2]
  | _ => rfl

end Result

def width : Action → Nat
  | .role _ t => t.width
  | _ => 0

def vars : Term → List Nat
  | .var i => [i]
  | .app _ x => vars x
  | .arr a b => vars a ++ vars b
  | _ => []

def mentions : Center.Clause → List Nat
  | .le a b => vars a ++ vars b
  | .same i j => [i,j]
  | .within i lo hi => i :: (lo ++ hi).flatMap vars

/-- Include all endpoints, including those in method payloads and in
    calls whose result is used only as an intermediate receiver. -/
def sourceSlots (g : Group) :=
  g.names ++ g.captured ++
  (g.names.flatMap fun i => vars (g.param i).ty ++ (g.bounds i).flatMap mentions) ++
  (g.calls.flatMap fun c => c.caller :: c.target :: vars c.arg) ++
  (g.dots.flatMap fun d => d.site.caller :: d.site.recv :: (vars d.arg ++ vars d.receiver))

def firstSlot (g : Group) := after (sourceSlots g)

theorem vars_exact {σ τ : Named.Env} (a) (agree : ∀ k ∈ vars a, σ k = τ k) :
    eval σ a = eval τ a := by
  induction a with
  | var i => exact agree i List.mem_cons_self
  | app k a ih => rw [eval,eval,ih agree]
  | arr a b ha hb =>
    rw [vars,List.forall_mem_append] at agree
    rw [eval,eval,ha agree.1,hb agree.2]
  | _ => rfl

end Fresh.Interval.Scc.Constrained
