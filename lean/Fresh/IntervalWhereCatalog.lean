import Fresh.IntervalWhereResolve

/-! A concrete caller supplies a finite receiver domain and a registry.
    The same registry handles all nested obligations, even if child
    inputs do not occur in that domain. -/
namespace Fresh.Interval.Where
open Named (Value eval)
open Scc Scc.Constrained

structure World where
  registry : Registry
  receivers : List Value
  field : Value → String → Option Value := fun _ _ => none

namespace World
variable (w : World)

def visible (i : Nat) (u : Value) :=
  match w.registry.resolve ⟨i,[u]⟩ with
  | none => []
  | some d => [d.impl]

def output (i : Nat) (u : Value) (j k : Nat) :=
  (w.registry.resolve ⟨i,[u]⟩).bind fun d => if d.impl = j then d.answer k else none

def catalog : Catalog :=
  {receivers := w.receivers, evidence := ⟨w.visible,w.field⟩, output := w.output}

theorem covers (u) : w.catalog.Covers u ↔ u ∈ w.receivers := by
  simp [Catalog.Covers,catalog]

def Provides (i : Nat) (u : Value) (keys : List Nat) (out : Named.Env) :=
  ∃ d, w.registry.Valid ∧ w.registry.Derives ⟨i,[u]⟩ d ∧
    ∀ k ∈ keys, d.answer k = some (out k)

theorem provides_exact (i u keys out) :
    (∃ j, Qualified.Only (w.catalog.evidence.visible i u) j ∧
      ∀ k ∈ keys, w.catalog.output i u j k = some (out k)) ↔
    w.Provides i u keys out := by
  have eq (d) := w.registry.resolve_exact ⟨i,[u]⟩ d
  simp only [Provides,← and_assoc,← eq,catalog,visible,output]
  cases w.registry.resolve ⟨i,[u]⟩ <;> simp [Qualified.Only,and_assoc]

def Checks (v : Center.Declarations) (σ : Named.Env) (f : Direct.Assignment) (r : Guard) :=
  let u := eval σ r.dot.receiver
  let result := σ r.dot.site.caller
  match r.action with
  | .role i t =>
    Center.Le v (t.interpret u (f r).params (f r).outputs) result ∧
      u ∈ w.receivers ∧ w.Provides i u t.outputs (f r).outputs
  | .field k => u ∈ w.receivers ∧ ∃ t, w.field u k = some t ∧ Center.Le v t result
  | .member _ => False

theorem checks_exact (v σ f r) :
    Direct.Checks v (some w.catalog) σ f r ↔ w.Checks v σ f r := by
  unfold Direct.Checks Checks
  cases r.action <;> simp only [Option.some.injEq,forall_eq',covers,provides_exact] <;> rfl

def GroupChecks (g : Group) (s : Selection) (i : Nat) (σ : Named.Env) :=
  let here := fun r : Guard => r ∈ s.guards ∧ (Online.stage g s.plan).Inside i r.dot.site.caller
  ∃ f : Direct.Assignment, (∀ r, here r → w.Checks g.variance σ f r) ∧
    ∀ r t, here r → here t → Direct.Compatible f r t

def At (g : Group) (s : Selection) : Nat → Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ g.names ∧ ∃ σ : Named.Env,
      (∀ k ∈ g.captured, σ k = ρ k) ∧
      (Online.stage g s.plan).Checks i (At g s n) σ ∧
      w.GroupChecks g s i σ ∧ t = eval σ ((Online.stage g s.plan).ty i)

def Instance (g : Group) (s : Selection) : Context :=
  fun i ρ t => ∃ n, w.At g s n i ρ t

theorem at_exact (g s n) : Direct.At g s (some w.catalog) n = w.At g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Direct.At,At,ih,Direct.GroupChecks,GroupChecks,checks_exact]

theorem instance_exact (g s) : Direct.Instance g s (some w.catalog) = w.Instance g s := by
  funext i ρ t
  simp only [Direct.Instance,Instance,at_exact]

end World
end Fresh.Interval.Where
