import Yulang.I143SymbolicTyping689
import Audit.I143C689TwoIndex

namespace Yulang.I143.C689.SymbolicAudit
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry
open SymbolicTyping (TypingAt Uniform)
open Common (Ty)
open Yulang.I141.C675 (Resolved)

def A : SymbolicCenter.Ref 2 := ⟨71,0⟩
def B : SymbolicCenter.Ref 2 := ⟨71,1⟩
def C : SymbolicCenter.Ref 2 := ⟨72,0⟩
def sites : Sites := ⟨2,0⟩
def positive : Input 2 := ⟨[A,C,A],author sites⟩
def split : Input 2 := ⟨[B,C,A],positive.ast⟩
def wrongDecl : Input 2 := ⟨[C,B,A],positive.ast⟩
def absent : Input 2 := ⟨[A,C],positive.ast⟩
def broken : Input 2 :=
  ⟨positive.table,.lam (.handler .all 0 (.request 2 (.lit .unit)) (.var 0)
    (.app (.lit .unit) (.var 2)))⟩

def expected : Alternative 2 := ⟨A,sites,positive.ast⟩

theorem observed_return : infer positive = .symbolic expected := rfl
theorem observed_defer : infer split = .deferred split := rfl

def immediateStatus (i : Input n) : Bool := match infer i with
  | .symbolic _ => true
  | .deferred _ => false

#guard immediateStatus positive
#guard [split,wrongDecl,absent,broken].all fun i => !(immediateStatus i)

theorem all_types (v : Fin 2 → Ty) :
    TypingAt positive v (expected.numeric v) :=
  SymbolicTyping.returned_has_minimum positive expected observed_return v

theorem latent_center (v : Fin 2 → Ty) :
    (expected.scheme v).effect.parameter = v A.center ∧
    (expected.scheme v).accepts = v A.center ∧
    (expected.scheme v).result = v A.center ∧
    (expected.scheme v).effect.declaration = A.declaration ∧
    (expected.scheme v).effect.weight = [0] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem split_is_ground_typed :
    TypingAt split (fun _ => .base .int) (FixedSend.minimum 71 (.base .int)) := by
  refine ⟨sites,A,B,rfl,rfl,rfl,⟨rfl,Common.subtype_refl _,Common.subtype_refl _⟩,?_⟩
  exact (TwoIndexSend.lambda_exact _ 2 0 71 (.base .int) rfl rfl _).mpr (C679.LetEta.comp_refl _)

theorem split_blocks_uniform : ¬ Uniform split := by
  intro h
  obtain ⟨a,ret⟩ := (SymbolicTyping.returns_iff_uniform split).mpr h
  rw [observed_defer] at ret
  contradiction

end Yulang.I143.C689.SymbolicAudit

#print axioms Yulang.I143.C689.SymbolicEntry.read_exact
#print axioms Yulang.I143.C689.SymbolicEntry.returned_exact
#print axioms Yulang.I143.C689.SymbolicEntry.unchanged_on_defer
#print axioms Yulang.I143.C689.SymbolicTyping.uniform_implies_alignment
#print axioms Yulang.I143.C689.SymbolicTyping.exact_when_aligned
#print axioms Yulang.I143.C689.SymbolicTyping.returns_iff_uniform
#print axioms Yulang.I143.C689.SymbolicTyping.sound
#print axioms Yulang.I143.C689.SymbolicTyping.complete
#print axioms Yulang.I143.C689.SymbolicTyping.principal
#print axioms Yulang.I143.C689.SymbolicAudit.observed_return
#print axioms Yulang.I143.C689.SymbolicAudit.latent_center
#print axioms Yulang.I143.C689.SymbolicAudit.split_is_ground_typed
#print axioms Yulang.I143.C689.SymbolicAudit.split_blocks_uniform
