import Yulang.I144ValuationObstructionC690

/-! The repair is intentionally a separate internal semantic interface.
An unvalidated packet is still pending. Its successful instantiations
may depend on the valuation; this is not a public syntax extension
or a modification of the fixed I-144 clauses. -/
namespace Yulang.I144.C690.IndexedResumption
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688

structure ModelScheme (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) where
  params : (Fin n → Ty) → Type
  interpret : (v : Fin n → Ty) → params v → Computation
  valid : ∀ v p, FamilySemantics.Typed table t v (interpret v p)

variable {table : List (SymbolicCenter.Ref n)} {t f x : Resolved 1}
def ModelScheme.Covers (a : ModelScheme table t) (v : Fin n → Ty) (out : Computation) : Prop :=
  ∃ p : a.params v, Comp.le Common.model (a.interpret v p) out

def fromPending (p : SymbolicApplication.Packet table f x) : ModelScheme table (.app f x) :=
  ⟨fun v => { _u : Unit // p.Holds v },fun v _ => p.result v,
    fun v witness => SymbolicApplication.admitted_result p v witness.property⟩

theorem exact_models (p : SymbolicApplication.Packet table f x) (v : Fin n → Ty) (out : Computation) :
    FamilySemantics.Typed table (.app f x) v out ↔ (fromPending p).Covers v out :=
  (SymbolicApplication.original_models p v out).trans
    ⟨fun ⟨allowed,above⟩ => ⟨⟨(),allowed⟩,above⟩,
      fun ⟨w,above⟩ => ⟨w.property,above⟩⟩

theorem accepts_iff_nonempty (p : SymbolicApplication.Packet table f x) (v : Fin n → Ty) :
    Nonempty ((fromPending p).params v) ↔ p.Holds v :=
  ⟨fun ⟨w⟩ => w.property,fun yes => ⟨⟨(),yes⟩⟩⟩

inductive AtValuation (p : SymbolicApplication.Packet table f x) (v : Fin n → Ty) where
  | checked (result : Computation) (exactModel : ∀ out,
      FamilySemantics.Typed table (.app f x) v out ↔ Comp.le Common.model result out)
  | empty (no : ∀ out, ¬ FamilySemantics.Typed table (.app f x) v out)
  | pending

/-- A compiler may construct this proof from its syntax/valuation test;
it is not an input field of the source program. Unsupported tests cannot
be confused with successful instances. -/
structure Gate (p : SymbolicApplication.Packet table f x) (v : Fin n → Ty) where
  answer : Bool
  exact : answer = true ↔ p.Holds v

def discharge (p : SymbolicApplication.Packet table f x) (v : Fin n → Ty)
    (tested : Option (Gate p v)) : AtValuation p v :=
  match tested with
  | none => .pending
  | some status =>
    if yes : status.answer = true then .checked (p.result v)
      (fun out => (SymbolicApplication.original_models p v out).trans
        ⟨And.right,fun more => ⟨status.exact.mp yes,more⟩⟩)
    else .empty (fun out typed => yes (status.exact.mpr
      ((SymbolicApplication.original_models p v out).mp typed).1))

end Yulang.I144.C690.IndexedResumption
