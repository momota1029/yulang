import Yulang.I146PositiveRootTrialC701
import Yulang.I146RetainedTreeSurfaceC701

/-! Independent normal form for the argument to a root call. A compound
argument can be an arbitrary nested pair or variant of the root and
literals; inference is compared to the ordinary source judgment. -/
namespace Yulang.I146.C701.Covariant.Data

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Covariant
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le rows_mono)
open Yulang.I144.C690.FamilySemantics (productComp le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty)

inductive Shape where
  | root
  | literal (b : Inference.Base)
  | pair (l r : Shape)
  | variant (tag : Nat) (child : Shape)
  deriving DecidableEq

def Shape.ast : Shape → Resolved s
  | .root => .var 0
  | .literal b => .lit b
  | .pair l r => .pair l.ast r.ast
  | .variant tag a => .variant tag a.ast

def Shape.input (p : Shape) : Input s := ⟨[],[],.lam (.app (.var 0) p.ast)⟩

def model : Shape → ArgModel
  | .root => ⟨id,fun h => h⟩
  | .literal b => ⟨fun _ => pure (.base b),fun _ => comp_refl _⟩
  | .pair l r => (model l).pair (model r)
  | .variant k a => ⟨fun x => (Common.variant k ((model a).eval x).1,((model a).eval x).2),
    fun h => ⟨(Common.common_variant_iff _ _ _).mpr ((model a).mono h).1,((model a).mono h).2⟩⟩

theorem argument_has_a_minimum (p : Shape) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) p.ast.embed out ↔ Comp.le Common.model ((model p).eval x) out := by
  induction p generalizing out with
  | root => exact mono_var rfl
  | literal b => exact Typing.lit_iff _ _ _ _
  | pair l r il ir =>
    change Typing [] ([.mono x] : List (Binding s)) (.pair l.ast.embed r.ast.embed) out ↔ _
    rw [Typing.pair_iff]
    constructor
    · rintro ⟨a,b,h,k,above⟩
      have al := (il _).mp h
      have br := (ir _).mp k
      exact le_trans _ (productComp a b) _ ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨al.1,br.1⟩,
        fun j hit => hit.elim (fun p => .inl (al.2 j p)) (fun p => .inr (br.2 j p))⟩ above
    · intro above
      exact ⟨_,_,(il _).mpr (comp_refl _),(ir _).mpr (comp_refl _),above⟩
  | variant tag child ih =>
    constructor
    · intro got
      cases got with
      | variant input bound =>
        rename_i childValue
        have known := (ih _).mp input
        exact le_trans _ (Common.variant tag childValue.1,childValue.2) _ ⟨(Common.common_variant_iff _ _ _).mpr known.1,known.2⟩ bound
    · intro above
      exact .variant ((ih _).mpr (comp_refl _)) above

def demands (p : Shape) (result : Computation) : Demands := [(model p,result)]

theorem profiled_source_results (p : Shape) (out : Computation) :
    Declarative (p.input (s := s)) out ↔
      ∃ answer raw,
        let d := clipped (demands p answer) raw
        Comp.le Common.model (fnValue d (evalRows d.2 answer) rowEmpty) out := by
  change Typing [] ([] : List (Binding s)) (.lam (.app (.var 0) p.ast.embed)) out ↔ _
  rw [Typing.lam_iff]
  have Q (answer : Computation) :=
    all_covariant_demand_models (demands p answer) (fun d => evalRows d.2 answer)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,b,proof,upper⟩
    obtain ⟨a,safe,ret⟩ := (exact_call_shape
      (Γ := [.mono x]) (fun _ => mono_var (v := x) (i := 0) rfl) (argument_has_a_minimum p x) _).mp proof
    have holds : satisfies (demands p a) x :=
      fun _ present => (List.mem_singleton.mp present).symm ▸ safe
    exact ⟨a,(Q a).mp ⟨x,holds,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,ret,Common.rowLe_refl _⟩) upper⟩⟩
  · rintro ⟨a,raw,upper⟩
    obtain ⟨x,test,above⟩ := (Q a).mpr ⟨raw,upper⟩
    refine ⟨x,evalRows x.2 a,(exact_call_shape (Γ := [.mono x])
      (fun _ => mono_var (v := x) (i := 0) rfl) (argument_has_a_minimum p x) _).mpr ?_,above⟩
    exact ⟨a,test _ List.mem_cons_self,comp_refl _⟩

end Yulang.I146.C701.Covariant.Data
