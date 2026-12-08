import Yulang.I144AliasDepthC692

/-! Replay of explicitly selected alias witnesses through the same
proof-carrying finite checker. Unknown is not a negative result for a
selected valuation or for the source. -/
namespace Yulang.I144.C692.Finite.AliasGate
open C691
open WitnessGate (Selection select)
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open BaseUnionCode (Mask)

def Clue : (z : AliasWitness.Code n k) → z.Params → Type
  | .ordinary z, p => WitnessGate.Clue z p
  | .alias z, p => Clue z p

def observe (v : Fin n → Mask) (rhs : OpenBody.Code n (m+1))
    (capture : Fin m → Computation) (flags : Purity capture) :
    (z : AliasWitness.Code n k) → (env : Fin k → Computation) → Purity env →
      (p : z.Params) → Clue z p → Check (z.Holds rhs (valuation v) capture env p) (z.read rhs (valuation v) capture env p)
  | .ordinary z, env, f, p, clue => WitnessGate.observe v rhs capture flags z env f p clue
  | .alias z, env, f, p, clue =>
    let formation := openCode v rhs (argumentEnv leastComputation capture)
      (pushPurity leastComputation capture (some pureEmpty) flags)
    let inner := observe v rhs capture flags z (argumentEnv leastComputation env)
      (pushPurity leastComputation env (some pureEmpty) f) p clue
    ⟨both? formation.holds inner.holds,inner.immediate⟩

def ReturnClue : (z : AliasReturn.Code n k) → z.Params → Type
  | .previous z, p => WitnessGate.LetClue z p
  | .generalized _ z, p => Clue z p

def observeReturn (v : Fin n → Mask) (env : Fin k → Computation) (flags : Purity env) :
    (z : AliasReturn.Code n k) → (p : z.Params) → ReturnClue z p →
      Check (z.Holds (valuation v) env p) (z.read (valuation v) env p)
  | .previous z, p, clue => WitnessGate.observeLet v env flags z p clue
  | .generalized rhs z, p, clue =>
    let formation := openCode v rhs (argumentEnv leastComputation env)
      (pushPurity leastComputation env (some pureEmpty) flags)
    let inner := observe v rhs env flags z (PolyLet.useEnvironment env)
      (pushPurity _ env (some pureEmpty) flags) p clue
    ⟨both? formation.holds inner.holds,inner.immediate⟩

def Choice : AliasEntry.Plan table t → Type
  | .root _ body => Σ w : body.code.Params, ReturnClue body.code w
  | .lambda _ body => Sample × (Σ w : body.code.Params, ReturnClue body.code w)

inductive Actual {s : Nat} (i : SymbolicEntry.Input n) (v : Fin n → Mask) where
  | inherited (prev : FamilyReplay.Outcome (Program.family (s := s) i))
  | pending (p : AliasEntry.Plan i.table i.ast)
  | unsuitable (p : AliasEntry.Plan i.table i.ast) (attempt : Choice p)
  | checked (p : AliasEntry.Plan i.table i.ast) (w : (p.scheme (s := s) i).Params (valuation v))

def Actual.label : Actual (s := s) i v → String
  | .inherited _ => "inherited"
  | .pending _ => "model pending"
  | .unsuitable _ _ => "witness unsuitable"
  | .checked _ _ => "witness checked"

def Actual.value : Actual (s := s) i v → Option Computation
  | .checked p w => some ((p.scheme (s := s) i).instantiate (valuation v) w)
  | _ => none

def chosen (v : Fin n → Mask) :
    (i : SymbolicEntry.Input n) → (p : AliasEntry.Plan i.table i.ast) → Choice p → Actual (s := s) i v
  | ⟨_,_⟩, .root e z => fun givenChoice =>
    let w := givenChoice.1
    let clue := givenChoice.2
    let p := AliasEntry.Plan.root e z
    let obs := observeReturn v BoundLambda.emptyEnv (fun j => j.elim0) z.code w clue
    match select obs.holds with
    | .pending => .pending p
    | .unsuitable _ => .unsuitable p ⟨w,clue⟩
    | .checked h => .checked p ⟨w,h⟩
  | ⟨_,.lam _⟩, .lambda e z => fun givenChoice =>
    let sample := givenChoice.1
    let w := givenChoice.2.1
    let clue := givenChoice.2.2
    let p := AliasEntry.Plan.lambda e z
    let obs := observeReturn v (BoundLambda.env sample.computation) (samplePurity sample) z.code w clue
    match select obs.holds with
    | .pending => .pending p
    | .unsuitable _ => .unsuitable p (sample,⟨w,clue⟩)
    | .checked h => .checked p ⟨(sample.computation,w),h⟩

def evaluate (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (choose : (p : AliasEntry.Plan i.table i.ast) → Option (Choice p)) :
    AliasEntry.Outcome (Program.family (s := s) i) → Actual (s := s) i v
  | .inherited prev => .inherited prev
  | .symbolic _ p => match choose p with
    | none => .pending p
    | some c => chosen v i p c

theorem actual_selection (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (p : AliasEntry.Plan i.table i.ast) (w : Choice p)
    (actual : AliasEntry.candidate (Program.family (s := s) i) = .symbolic i p)
    (pick : (p : AliasEntry.Plan i.table i.ast) → Option (Choice p)) (givenChoice : pick p = some w) :
    evaluate i v pick (AliasEntry.candidate (Program.family (s := s) i)) = chosen v i p w := by
  simp only [actual,evaluate,givenChoice]

theorem checked_source (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (checked : Actual (s := s) i v) (out : Computation) (available : checked.value = some out) :
    Typed (Program.family (s := s) i) (valuation v) out := by
  cases checked <;> try contradiction
  case checked p w =>
    have same := Option.some.inj available
    subst out
    exact (p.scheme (s := s) i).sound _ w

end Yulang.I144.C692.Finite.AliasGate
