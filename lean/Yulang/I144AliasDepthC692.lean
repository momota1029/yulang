import Yulang.I144AliasControlsC692

/-! Unbounded forwarding depth with no additional witness per alias.
Only the terminal genuine use may introduce an instantiation parameter. -/
namespace Yulang.I144.C692.AliasDepth
open C691
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open CommonEffectRequestGeneration (Computation)

def depth : AliasWitness.Code n k → Nat
  | .ordinary _ => 0
  | .alias p => depth p + 1

def chain : Nat → Resolved 1
  | 0 => .var 0
  | l+1 => .letE (AliasWitness.forward 1 0) (chain l)

variable {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}
variable {rhs : OpenBody.Packet table (m+1) e}

theorem compile_depth (l : Nat) (mask : Fin (k+1) → Bool) (top : mask 0 = true) :
    ∃ p, AliasWitness.compile rhs mask (chain l) = some p ∧ depth p.code = l := by
  induction l generalizing k with
  | zero =>
    have bound : 0 < k+1 := Nat.zero_lt_succ k
    have hit : mask ⟨0,bound⟩ = true := top
    cases base : PolyBody.compile rhs mask (.var 0) with
    | none =>
      refine ⟨AliasWitness.ordinary (PolyWitness.value ⟨0,bound⟩ hit), ?_,rfl⟩
      simp [chain,AliasWitness.compile,PolyWitness.compile,PolyWitness.prefer,base,top,bound]
      exact ⟨_,rfl,rfl⟩
    | some prior =>
      refine ⟨AliasWitness.ordinary (PolyWitness.known prior), ?_,rfl⟩
      simp [chain,AliasWitness.compile,PolyWitness.compile,PolyWitness.prefer,base]
  | succ l ih =>
    obtain ⟨p,actual,d⟩ := ih (AliasWitness.aliasMask mask) rfl
    have bound : 0 < k+1 := Nat.zero_lt_succ k
    have picked : mask ⟨0,bound⟩ = true := top
    refine ⟨AliasWitness.aliasStep ⟨0,bound⟩ picked p, ?_, ?_⟩
    · simp [chain, AliasWitness.forward, AliasWitness.compile, bound,top,actual]
      rfl
    · exact congrArg (·+1) d

def arity : AliasWitness.Code n k → Type
  | .ordinary p => p.Params
  | .alias p => arity p

theorem arity_exact (p : AliasWitness.Code n k) : p.Params = arity p := by
  induction p with
  | ordinary => rfl
  | alias p h => exact h

theorem alias_adds_no_parameter (p : AliasWitness.Code n (k+1)) :
    (AliasWitness.Code.alias p).Params = p.Params := rfl

end Yulang.I144.C692.AliasDepth
