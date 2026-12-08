import Yulang.I146FamilyDataLayerC701

/-! Independent source theorem for any binary product of callback
handlers which remove the same resolved operation identity. The
local arm value may vary by leaf, as may the handled call result. -/
namespace Yulang.I146.C701.Callback

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation Permission)
open CommonEffectRecursiveSource (Typing Binding SemanticSignature)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I146.C698.Shared (return_relay_handler)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty rowJoin)
open CommonSignedRows (commonResidual)

inductive Trace (table : List (SymbolicCenter.Ref n)) (key : Nat) where
  | leaf (op : Nat) (ref : SymbolicCenter.Ref n)
      (look : table[op]? = some ref) (identity : ref.declaration = key)
      (perm : Permission) (allowed : perm.allows key = true) (value : Inference.Base)
  | pair (a b : Trace table key)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

def Trace.ast : Trace table key → Resolved 1
  | .leaf op _ _ _ perm _ out => .handler perm op (.app (.var 0) (.lit .unit)) (.var 0) (.lit out)
  | .pair a b => .pair a.ast b.ast

def Trace.input (p : Trace table key) : SymbolicEntry.Input n := ⟨table,.lam p.ast⟩

def Trace.count : Trace table key → Nat
  | .leaf .. => 1
  | .pair a b => a.count+b.count

abbrev Results := Nat → Computation
abbrev Values := Nat → Common.Ty

def unitInput : Computation := pure (.base .unit)

def Trace.value (ρ : Values) (j : Nat) : Trace table key → Common.Ty
  | .leaf _ _ _ _ _ _ b => .union (ρ j) (.base b)
  | .pair a b => Common.pair (a.value ρ j) (b.value ρ (j+a.count))

def Trace.residual (f : Common.Row) (ρ : Results) (j : Nat) : Trace table key → Common.Row
  | .leaf .. => commonResidual [key] (rowJoin f (ρ j).2)
  | .pair a b => rowJoin (a.residual f ρ j) (b.residual f ρ (j+a.count))

def result (p : Trace table key) (f : Common.Row) (ρ : Results) (j : Nat) : Computation :=
  (p.value (fun k => (ρ k).1) j,p.residual f ρ j)

def Obligations (p : Trace table key) (f : Computation) (ρ : Results) (j : Nat) : Prop :=
  ∀ k, j ≤ k → k < j+p.count →
    Common.Subtype f.1 (Comp.arrow Common.model unitInput (ρ k))

theorem count_positive (p : Trace table key) : 0 < p.count := by
  induction p with
  | leaf _ _ _ _ _ _ _ => exact Nat.zero_lt_succ _
  | pair a b ia ib => change 0 < a.count + b.count; omega

theorem results_are_local (p : Trace table key) (f : Common.Row) (ρ τ : Results) (j : Nat)
    (same : ∀ k, j ≤ k → k < j+p.count → ρ k = τ k) :
    result p f ρ j = result p f τ j := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ _ =>
    have found := same j (Nat.le_refl _) (by simp [Trace.count])
    simp only [result,Trace.value,Trace.residual,found]
  | pair l r il ir =>
    have L := il j (fun k lo hi => same k lo (by simp only [Trace.count]; omega))
    have R := ir (j+l.count) (fun k lo hi => same k (by omega) (by simp only [Trace.count]; omega))
    change productComp (result l f ρ j) (result r f ρ (j+l.count)) =
      productComp (result l f τ j) (result r f τ (j+l.count))
    rw [L,R]

theorem source_body_models (p : Trace table key) (v : Fin n → Common.Ty)
    (f : Computation) (j : Nat) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) [.mono f] p.ast.embed out ↔
      ∃ ρ : Results, Obligations p f ρ j ∧ Comp.le Common.model (result p f.2 ρ j) out := by
  induction p generalizing j out with
  | leaf op ref lookup identity perm permitted b =>
    have found := SymbolicTyping.declarations_found table v op ref lookup
    have allows : perm.allows (Yulang.I143.C687.FixedSend.sig ref.declaration (v ref.center)).key = true := by
      change perm.allows ref.declaration = true
      rwa [identity]
    have proof := return_relay_handler (Γ := ([.mono f] : List (Binding 1)))
      (F := f) (callee := .var 0) (payload := .lit .unit) (X := unitInput) perm op _ found allows
      (fun _ => mono_var (v := f) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) b out
    refine proof.trans ?_
    constructor
    · rintro ⟨a,use,bound⟩
      refine ⟨fun _ => a,fun _ _ _ => use,?_⟩
      change Comp.le Common.model (.union a.1 (.base b),commonResidual [key] (rowJoin f.2 a.2)) out
      exact identity ▸ bound
    · rintro ⟨ρ,uses,bound⟩
      refine ⟨ρ j,uses j (Nat.le_refl _) (by simp [Trace.count]),?_⟩
      rw [show (Yulang.I143.C687.FixedSend.sig ref.declaration (v ref.center)).key = key from identity]
      exact bound
  | pair l r il ir =>
    change Typing (SymbolicTyping.semantics table v) [.mono f] (.pair l.ast.embed r.ast.embed) out ↔ _
    rw [Typing.pair_iff]
    constructor
    · rintro ⟨lout,rout,L,R,upper⟩
      obtain ⟨a,af,ar⟩ := (il j _).mp L
      obtain ⟨b,bf,br⟩ := (ir (j+l.count) _).mp R
      let all : Results := fun k => if k < j+l.count then a k else b k
      have left := results_are_local l f.2 all a j (fun k _ hi => ite_eq_left hi)
      have right := results_are_local r f.2 all b (j+l.count) (fun k lo _ => ite_eq_right (Nat.not_lt.mpr lo))
      refine ⟨all,?_,le_trans _ _ _ ?_ upper⟩
      · intro k lo hi
        simp only [Trace.count] at hi
        by_cases before : k < j+l.count
        · rw [show all k = a k from ite_eq_left before]
          exact af k lo before
        · rw [show all k = b k from ite_eq_right before]
          exact bf k (by omega) (by omega)
      · change Comp.le Common.model (productComp (result l f.2 all j) (result r f.2 all (j+l.count)))
          (productComp lout rout)
        rw [left,right]
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨ar.1,br.1⟩,
          fun k mem => mem.elim (fun hit => .inl (ar.2 k hit)) (fun hit => .inr (br.2 k hit))⟩
    · rintro ⟨ρ,okay,bound⟩
      have L : Obligations l f ρ j := fun k lo hi => okay k lo (by simp only [Trace.count]; omega)
      have R : Obligations r f ρ (j+l.count) := fun k lo hi =>
        okay k (by omega) (by simp only [Trace.count]; omega)
      exact ⟨_,_,(il j _).mpr ⟨ρ,L,comp_refl _⟩,
        (ir (j+l.count) _).mpr ⟨ρ,R,comp_refl _⟩,bound⟩

end Yulang.I146.C701.Callback
