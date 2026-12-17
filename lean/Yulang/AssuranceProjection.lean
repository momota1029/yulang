import Yulang.AssuranceLimit
import Yulang.SccHybrid
import Yulang.SccScalarRead

/-!
Connect graph observations to the same judgment and the same execution.
The two graphs, the seed interpretation, and the consumer that assembles
a candidate assignment are explicit inputs. No hypothesis says that
the consumer is sound, complete or even monotone. Both implementations
give it the same arguments. Whether the front end chose the right
graphs is a separate question.
-/
namespace Yulang.UnifiedInference.SccProjection.Input

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)

variable {n : Nat} {Key β : Type} (d : Input β)

def solve (values : Nat → CoreType n Key) (rows : Nat → SetRow n Key) :=
  d.fast.onDemand values rows

theorem solve_eq (bounds : d.Valid) (values : Nat → CoreType n Key)
    (rows : Nat → SetRow n Key) : d.solve values rows = d.reference values rows :=
  (Ports.onDemand_eq (d.fast_valid.mpr bounds) ..).trans (d.fast_eq bounds ..)

theorem execute_eq (bounds : d.Valid) (values : Nat → CoreType n Key) (rows : Nat → SetRow n Key)
    (enableV enableR : Nat → Bool) :
    let p : Ports β := ⟨hybrid d.values d.valueSeeds enableV, hybrid d.rows d.rowSeeds enableR,
      d.valueAt, d.rowAt⟩
    p.onDemand values rows = d.solve values rows := by
  let p : Ports β := ⟨hybrid d.values d.valueSeeds enableV, hybrid d.rows d.rowSeeds enableR,
    d.valueAt, d.rowAt⟩
  have valid : p.Valid := by
    apply Local.ports
    · dsimp only [p]
      rw [hybrid_eq bounds.1.1]
      exact algorithm_ok bounds.1.1 bounds.1.2
    · dsimp only [p]
      rw [hybrid_eq bounds.2.1]
      exact algorithm_ok bounds.2.1 bounds.2.2
  exact (p.onDemand_eq valid values rows).trans ((p.shared_eq valid values rows).trans
    ((d.reference_eq values rows).trans (d.solve_eq bounds values rows).symm))

/-- A replay against external arrays establishes both well-formedness
of the inputs and the same results, even if another representative or
topological order was chosen. Neither search order is assumed. -/
theorem checked_eq {vRoots rRoots : Array Nat} {vRows rRows : Graph}
    (hv : Kernel.check ⟨d.values, d.valueSeeds, vRoots, vRows⟩)
    (hr : Kernel.check ⟨d.rows, d.rowSeeds, rRoots, rRows⟩)
    (values : Nat → CoreType n Key) (rows : Nat → SetRow n Key) :
    let p := d.replay vRoots rRoots vRows rRows
    d.Valid ∧ p.onDemand values rows = d.solve values rows := by
  have accepted : (d.replay vRoots rRoots vRows rRows).Valid :=
    ⟨Kernel.accepts hv, Kernel.accepts hr⟩
  have bounds : d.Valid := ⟨Trace.input_bounds accepted.1, Trace.input_bounds accepted.2⟩
  exact ⟨bounds, (Ports.onDemand_eq accepted values rows).trans
    ((d.replay_eq hv hr values rows).2.trans (d.solve_eq bounds values rows).symm)⟩

end Yulang.UnifiedInference.SccProjection.Input

namespace Yulang.UnifiedInference.Assurance

open DictionaryParameters
open FieldInference (Layout)
open OperationalTyping (Env)
open InfiniteOperationalCorrespondence (CoreComp)
open RecursiveExecution (Ctx)
open QualifiedExecution (Source Artifact scheme runShared)
open QualifiedExecution.ProductPackets
open QualifiedJudgment (Guarantee)

variable {n : Nat} {Key Leaf α : Type} [DecidableEq Key]
variable {sig : QualifiedExecution.ProductPackets.Signature Key α} {keys : List Key}
  {tag : Leaf → Inference.Base} {δ : Decls n Key (Data Leaf)} {Γ : List Layout}
  {ctx : Ctx n Key (Nat ⊕ α)} {src : Source n Key (Data Leaf)}
  {out : Artifact δ (layouts sig keys Γ) α} {σ : Assignment n Key α} {c : CoreComp n Key}


variable {env : Registers n Key Leaf Γ} {cut : Nat} {s : QualifiedExecution.Scheme n Key α}
variable {β : Type} {d : SccProjection.Input β}
    (values : Nat → InfiniteOperationalCorrespondence.CoreType n Key)
    (rows : Nat → RecursiveRows.SetRow n Key)
    (fill : (β → CoreComp n Key) → Assignment n Key α)

/-- Exactness compares *all* solutions at each assignment, not a
sample of public type strings or the success of running a client. -/
theorem solve_iff {l} (bounds : d.Valid) (valid : ValidDecls δ)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx
      (fill (d.reference values rows)) env) :
    (∃ out s, build δ sig keys tag cut Γ ctx src = some (out, s) ∧ out.client.layout = l ∧
      QualifiedExecution.Instance δ s (fill (d.solve values rows)) c) ↔
    Judgment δ sig keys tag Γ ctx src (fill (d.reference values rows)) env l c := by
  rw [d.solve_eq bounds]
  exact optimized_iff valid inputs

/-- Both projections are computed by the verified algorithm. The
bounds require valid vertex indices, no proposed SCC certificate. -/
theorem solved (bounds : d.Valid) (valid : ValidDecls δ)
    (ok : build δ sig keys tag cut Γ ctx src = some (out, s))
    (typed : QualifiedExecution.Instance δ s (fill (d.solve values rows)) c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx
      (fill (d.reference values rows)) env) :
    SafePrefix δ sig keys tag Γ ctx src out (fill (d.reference values rows)) env c ∧
      ∃ seq, Observations δ sig keys tag Γ out (fill (d.reference values rows)) env c seq := by
  rw [d.solve_eq bounds] at typed
  exact optimized_observations valid ok typed inputs

theorem replayed {vRoots rRoots : Array Nat} {vRows rRows : SccProjection.Graph}
    (hv : SccProjection.Kernel.check ⟨d.values, d.valueSeeds, vRoots, vRows⟩)
    (hr : SccProjection.Kernel.check ⟨d.rows, d.rowSeeds, rRoots, rRows⟩)
    (valid : ValidDecls δ) (ok : build δ sig keys tag cut Γ ctx src = some (out, s))
    (typed : QualifiedExecution.Instance δ s
      (fill ((d.replay vRoots rRoots vRows rRows).onDemand values rows)) c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx
      (fill (d.reference values rows)) env) :
    SafePrefix δ sig keys tag Γ ctx src out (fill (d.reference values rows)) env c ∧
      ∃ seq, Observations δ sig keys tag Γ out (fill (d.reference values rows)) env c seq := by
  obtain ⟨bounds, same⟩ := d.checked_eq hv hr values rows
  rw [same] at typed
  exact solved values rows fill bounds valid ok typed inputs

end Yulang.UnifiedInference.Assurance
