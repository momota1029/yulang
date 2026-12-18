/-! Scheduling independent declaration checks after execution. The graph
overapproximates dependencies in both directions. A partition must contain
every strict root and keep adjacent declarations on the same side.

The observation includes the effects already performed, even if the VM
returned a failure. We assume termination when collecting both results. -/
namespace Yulang.RunBeforeCheck

variable {ι : Type} {edge : ι → ι → Prop} {early : ι → Prop}

inductive Path (edge : ι → ι → Prop) : ι → ι → Prop where
  | here (a) : Path edge a a
  | next {a b c} : Path edge a b → edge b c → Path edge a c

theorem stays {a b : ι} (closed : ∀ i j, edge i j → (early i ↔ early j))
    (path : Path edge a b) : early a ↔ early b := by
  induction path with
  | here => exact Iff.rfl
  | next _ e ih => exact ih.trans (closed _ _ e)

theorem checked (early valid : ι → Prop) [DecidablePred early] :
    ((∀ i, early i → valid i) ∧ (∀ i, ¬ early i → valid i)) ↔ ∀ i, valid i := by
  constructor
  · intro h i
    by_cases hi : early i
    · exact h.1 i hi
    · exact h.2 i hi
  · intro h
    exact ⟨fun i _ => h i, fun i _ => h i⟩

variable {Trace Error Value Diagnostic : Type}

/-- A late diagnosis extends the observation without rerunning the VM. -/
def finish (vm : Trace × Except Error Value) (check : Unit → Option Diagnostic) :=
  (vm, check ())

theorem failure (trace : Trace) (err : Error) (check : Unit → Option Diagnostic) :
    finish (trace, Except.error (α := Value) err) check =
      ((trace, Except.error err), check ()) := rfl

end Yulang.RunBeforeCheck
