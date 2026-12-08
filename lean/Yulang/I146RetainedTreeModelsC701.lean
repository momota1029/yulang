import Yulang.I146RetainedCallWalkC701

/-! A recursive syntax for an independent all-model proof. Neither
membership nor its declarative semantics refers to the runtime traversal. -/
namespace Yulang.I146.C701.TreeModel

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C700.SelfDemand (Inputs closeRoot close_root_exact)
open Yulang.I146.C699.Local.Seed.Transport (CapturedInput FitsCapture)
open Yulang.I145.C697.Arrow (fnValue evalRows rows_mono arrow_le)
open Yulang.I144.C690.FamilySemantics (productComp le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty)

inductive Arg where
  | root
  | lit (b : Inference.Base)
  deriving DecidableEq

inductive Tree where
  | value (a : Arg)
  | call (a : Arg)
  | pair (l r : Tree)
  deriving DecidableEq

def Arg.ast : Arg → Resolved s
  | .root => .var 0
  | .lit b => .lit b

def Arg.captured : Arg → CapturedInput
  | .root => .direct
  | .lit b => .fixed (pure (.base b))

def Tree.ast : Tree → Resolved s
  | .value a => a.ast
  | .call a => .app (.var 0) a.ast
  | .pair l r => .pair l.ast r.ast

def Tree.input (t : Tree) : Input s := ⟨[],[],.lam t.ast⟩

def Tree.count : Tree → Nat
  | .value _ => 0
  | .call _ => 1
  | .pair l r => l.count + r.count

def Tree.hasSelf : Tree → Bool
  | .value _ | .call (.lit _) => false
  | .call .root => true
  | .pair l r => l.hasSelf || r.hasSelf

abbrev Results := Nat → Computation

def Tree.uses (ρ : Results) (k : Nat) : Tree → List (CapturedInput × Computation)
  | .value _ => []
  | .call a => [(a.captured,ρ k)]
  | .pair l r => l.uses ρ k ++ r.uses ρ (k+l.count)

def Tree.result (x : Computation) (ρ : Results) (k : Nat) : Tree → Computation
  | .value a => a.captured.eval x
  | .call _ => evalRows x.2 (ρ k)
  | .pair l r => productComp (l.result x ρ k) (r.result x ρ (k+l.count))

theorem result_monotone (t : Tree) (ρ : Results) (k : Nat)
    {x y : Computation} (h : Comp.le Common.model x y) :
    Comp.le Common.model (t.result x ρ k) (t.result y ρ k) := by
  induction t generalizing k with
  | value a => exact a.captured.narrow h
  | call a => exact rows_mono h.2 (comp_refl _)
  | pair l r il ir =>
    have L := il k
    have R := ir (k+l.count)
    exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨L.1,R.1⟩,
      fun j m => m.elim (fun hit => .inl (L.2 j hit)) (fun hit => .inr (R.2 j hit))⟩

theorem uses_and_result_local (t : Tree) (ρ τ : Results) (k : Nat) (x : Computation)
    (eq : ∀ j, k ≤ j → j < k+t.count → ρ j = τ j) :
    t.uses ρ k = t.uses τ k ∧ t.result x ρ k = t.result x τ k := by
  induction t generalizing k with
  | value a => exact ⟨rfl,rfl⟩
  | call a =>
    have same := eq k (Nat.le_refl _) (by simp [Tree.count])
    exact ⟨by rw [Tree.uses,same] <;> rfl,by rw [Tree.result,same] <;> rfl⟩
  | pair l r il ir =>
    have L := il k (fun j low high => eq j low (by simp only [Tree.count]; omega))
    have R := ir (k+l.count) (fun j low high => eq j (by omega) (by simp only [Tree.count]; omega))
    exact ⟨by rw [Tree.uses,L.1,R.1] <;> rfl,by rw [Tree.result,L.2,R.2] <;> rfl⟩

theorem arg_minimum (a : Arg) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) a.ast.embed out ↔
      Comp.le Common.model (a.captured.eval x) out := by
  cases a with
  | root => exact mono_var rfl
  | lit b => exact Typing.lit_iff _ _ _ _

theorem input_models (t : Tree) (k : Nat) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) t.ast.embed out ↔
      ∃ ρ, FitsCapture x.1 x (t.uses ρ k) ∧ Comp.le Common.model (t.result x ρ k) out := by
  induction t generalizing k out with
  | value a =>
    rw [Tree.ast,arg_minimum]
    exact ⟨fun h => ⟨fun _ => x,by simp [Tree.uses,FitsCapture],h⟩,fun ⟨_,_,h⟩ => h⟩
  | call a =>
    change Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) a.ast.embed) out ↔ _
    rw [exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl) (arg_minimum a x)]
    constructor
    · rintro ⟨result,fit,bound⟩
      exact ⟨fun _ => result,fun q mem => (List.mem_singleton.mp mem).symm ▸ fit,bound⟩
    · rintro ⟨ρ,fit,bound⟩
      exact ⟨ρ k,fit _ List.mem_cons_self,bound⟩
  | pair l r il ir =>
    change Typing [] ([.mono x] : List (Binding s)) (.pair l.ast.embed r.ast.embed) out ↔ _
    rw [Typing.pair_iff]
    constructor
    · rintro ⟨u,v,lu,rv,above⟩
      obtain ⟨a,A,au⟩ := (il k u).mp lu
      obtain ⟨b,B,bv⟩ := (ir (k+l.count) v).mp rv
      let merged : Results := fun j => if j < k+l.count then a j else b j
      have L := uses_and_result_local l merged a k x (fun j _ hi => ite_eq_left hi)
      have R := uses_and_result_local r merged b (k+l.count) x
        (fun j lo _ => ite_eq_right (Nat.not_lt.mpr lo))
      refine ⟨merged,?_,le_trans _ _ _ ?_ above⟩
      · intro p seen
        rw [Tree.uses,L.1,R.1,List.mem_append] at seen
        exact seen.elim (A p) (B p)
      · rw [Tree.result,L.2,R.2]
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨au.1,bv.1⟩,
          fun j mem => mem.elim (fun q => .inl (au.2 j q)) (fun q => .inr (bv.2 j q))⟩
    · rintro ⟨ρ,fit,above⟩
      exact ⟨_,_,(il k _).mpr ⟨ρ,fun p seen => fit p (List.mem_append_left _ seen),comp_refl _⟩,
        (ir (k+l.count) _).mpr ⟨ρ,fun p seen => fit p (List.mem_append_right _ seen),comp_refl _⟩,above⟩

theorem closed_tree_models (t : Tree) (k : Nat) (out : Computation) :
    Declarative (t.input (s := s)) out ↔
      ∃ (ρ : Results) (raw : Computation),
        let x := closeRoot raw (t.uses ρ k)
        Comp.le Common.model (fnValue x (t.result x ρ k) rowEmpty) out := by
  change Typing [] ([] : List (Binding s)) (.lam t.ast.embed) out ↔ _
  rw [Typing.lam_iff]
  have Q (ρ : Results) := close_root_exact (t.uses ρ k) (fun x => t.result x ρ k)
    (fun _ _ h _ => result_monotone t ρ k h) out
  constructor
  · rintro ⟨x,b,ok,le⟩
    obtain ⟨ρ,fit,lower⟩ := (input_models t k x b).mp ok
    exact ⟨ρ,(Q ρ).mp ⟨x,fit,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,lower,Common.rowLe_refl _⟩) le⟩⟩
  · rintro ⟨ρ,raw,lower⟩
    obtain ⟨x,fit,up⟩ := (Q ρ).mpr ⟨raw,lower⟩
    exact ⟨x,t.result x ρ k,(input_models t k x _).mpr ⟨ρ,fit,comp_refl _⟩,up⟩

end Yulang.I146.C701.TreeModel
