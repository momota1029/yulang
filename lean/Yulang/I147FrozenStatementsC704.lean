import Yulang.I147FrozenExteriorC704

/-! I-147 fixed statements, not axioms and not assertions that all
three have been proved. Their inputs are the actual resolved program
and independent admissibility and source-membership judgments. -/
namespace Yulang.I147.C704.Fixed

open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Admissible Typed Valuation Outcome)
open CommonEffectRequestGeneration (Computation)

/-- (a) All and only the ordinary value/row results under any centre
valuation, via instantiation and subsumption of actual output. -/
def CompleteExact : Prop :=
  ∀ (s n : Nat) (p : Program s n), Admissible p → FPrime p →
    ∀ (v : Valuation p) (out : Computation),
      Typed p v out ↔ ∃ alternative ∈ (run p).results, alternative.Up v out

/-- (b) One actual scheme covers all valuations and all results of
each inhabited admissible source in the frozen fragment. -/
def Principal : Prop :=
  ∀ (s n : Nat) (p : Program s n), Admissible p → FPrime p →
    (∃ v : Valuation p, ∃ out : Computation, Typed p v out) →
      ∃ alternative ∈ (run p).results,
        ∀ (v : Valuation p) (out : Computation), Typed p v out ↔ alternative.Up v out

/-- (c) Refutation soundness over every admissible input, not only F′. -/
def RejectionSound : Prop :=
  ∀ (s n : Nat) (p : Program s n), Admissible p →
    (run p).isRejected = true → ∀ (v : Valuation p) (out : Computation), ¬ Typed p v out

end Yulang.I147.C704.Fixed
