import Yulang.I144OpenValidationC692

/-! Check the already compiled generalized body. In particular a call
uses the row evidence for its own argument, with the same capture
evidence as every other call. -/
namespace Yulang.I144.C692.Finite
open C691
open Yulang.I143.C689
open BaseUnionCode (Mask)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)

def polyCode (v : Fin n → Mask) (rhs : OpenBody.Code n (m+1))
    (cap : Fin m → Computation) (captureProof : Purity cap) :
    (z : PolyBody.Code n k) → (env : Fin k → Computation) → Purity env →
    Check (z.Holds rhs (valuation v) cap env) (z.read rhs (valuation v) cap env)
  | .closed z, _, _ => composed v z
  | .mono j, _, flags => ⟨some (truth _ trivial),flags j⟩
  | .polyCall _ a, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    let arg := a.read rhs (valuation v) cap env
    let b := openCode v rhs (argumentEnv arg cap) (pushPurity arg cap p.immediate captureProof)
    ⟨both? p.holds b.holds,b.immediate⟩
  | .importedCall root a, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    let accepts := pureArgument (a.read rhs (valuation v) cap env) p.immediate (root.interpret (valuation v)).accepts
    ⟨both? p.holds accepts,some (importedPurity root (valuation v))⟩
  | .pair a b, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    let q := polyCode v rhs cap captureProof b env flags
    ⟨both? p.holds q.holds,pureTestJoin _ _ p.immediate q.immediate⟩
  | .variant _ a, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    ⟨p.holds,p.immediate⟩
  | .branch g a b, env, flags =>
    let c := polyCode v rhs cap captureProof g env flags
    let p := polyCode v rhs cap captureProof a env flags
    let q := polyCode v rhs cap captureProof b env flags
    let isBool := checkType (g.read rhs (valuation v) cap env).1 (.base .bool)
    ⟨both? (both? c.holds isBool) (both? p.holds q.holds),
      pureTestJoin _ _ c.immediate (pureTestJoin _ _ p.immediate q.immediate)⟩
  | .record _ a b, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    let q := polyCode v rhs cap captureProof b env flags
    ⟨both? p.holds (both? q.holds (some (width (b.read rhs (valuation v) cap env).1))),
      pureTestJoin _ _ p.immediate q.immediate⟩
  | .field tag a, env, flags =>
    let p := polyCode v rhs cap captureProof a env flags
    ⟨both? p.holds (some (available tag (a.read rhs (valuation v) cap env).1)),p.immediate⟩

def letCode (v : Fin n → Mask) (env : Fin k → Computation) (flags : Purity env) :
    (z : PolyLet.Code n k) → z.Formation →
    Check (z.Holds (valuation v) env) (z.read (valuation v) env)
  | .ordinary a, _ => openCode v a env flags
  | .generalized rhs body, formation =>
    let a := openCode v rhs (argumentEnv leastComputation env)
      (pushPurity leastComputation env (some pureEmpty) flags)
    let b := polyCode v rhs env flags body (PolyLet.useEnvironment env) (pushPurity _ env (some pureEmpty) flags)
    ⟨move? (both? a.holds b.holds) (and_congr (formation (valuation v) env).symm Iff.rfl),
      b.immediate⟩

end Yulang.I144.C692.Finite
