import Yulang.I146HigherSelfActualReadbackC701

/-! The double-crossing calculation is compositional: any independently
proved positive captured argument may appear under the inner call.
Here the parameterized theorem is instantiated by arbitrary named-root
pair/variant payloads. -/
namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Declarative Input)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Covariant (ArgModel Demands all_covariant_demand_models)
open Yulang.I146.C701.Covariant.Data (Shape model)
open Yulang.I145.C697.Arrow (evalRows arrow_le rows_mono fnValue)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I145.C697.Clamp (upper_left)
open Yulang.I144.C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)
open Common (rowEmpty rowLe_refl)

def innerArg (payload : ArgModel) (value : Computation) (row : Common.Row) : ArgModel :=
  ⟨fun x => returnedClosure (payload.eval x) value row,
    fun h => returned_closure_is_covariant _ _ _ _ (payload.mono h)⟩

def LocalMinimum (p : Expr s) (a : ArgModel) : Prop :=
  ∀ g x out, Typing [] [.mono g,.mono x] p out ↔ Comp.le Common.model (a.eval x) out

theorem exact_inner_capture_of_minimum (p : Expr s) (a : ArgModel) (minimum : LocalMinimum p a)
    (x out : Computation) :
    Typing [] [.mono x] (.lam (.app (.var 0) p)) out ↔
      ∃ value row, Comp.le Common.model ((innerArg a value row).eval x) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨g,b,inside,above⟩
    obtain ⟨ret,applied,upper⟩ := (exact_call_shape (Γ := [.mono g,.mono x])
      (fun _ => mono_var (v := g) (i := 0) rfl) (minimum g x) _).mp inside
    have accepts : Comp.le Common.model g (fnArg (a.eval x) ret g.2) :=
      ⟨(inter_upper_iff _ _ _).mpr ⟨applied,subtype_top _⟩,rowLe_refl _⟩
    exact ⟨ret,g.2,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨accepts,upper,rowLe_refl _⟩) above⟩
  · rintro ⟨ret,rows,upper⟩
    let g := fnArg (a.eval x) ret rows
    refine ⟨g,evalRows g.2 ret,?_,upper⟩
    apply (exact_call_shape (Γ := [.mono g,.mono x])
      (fun _ => mono_var (v := g) (i := 0) rfl) (minimum g x) _).mpr
    exact ⟨ret,upper_left _ _,comp_refl _⟩

theorem exact_outer_capture_of_minimum (p : Expr s) (a : ArgModel) (minimum : LocalMinimum p a)
    (x out : Computation) :
    Typing [] [.mono x] (.app (.var 0) (.lam (.app (.var 0) p))) out ↔
      ∃ value row result,
        Common.Subtype x.1 (Comp.arrow Common.model ((innerArg a value row).eval x) result) ∧
        Comp.le Common.model (evalRows x.2 result) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨domain,ret,er,fn,argument,above⟩
    obtain ⟨value,row,below⟩ := (exact_inner_capture_of_minimum p a minimum x _).mp argument
    have callable := (mono_var (v := x) (i := 0) rfl).mp fn
    obtain ⟨answer,read,applyTo,bound⟩ := (constrain_to_argument x ((innerArg a value row).eval x) out).mp
      ⟨domain,ret,er,callable,below,above⟩
    exact ⟨value,row,answer,applyTo.1,le_trans _ _ _ (rows_mono applyTo.2 (comp_refl _)) bound⟩
  · rintro ⟨value,row,result,fit,above⟩
    refine ⟨(innerArg a value row).eval x,result,x.2,?_,?_,above⟩
    · exact .var rfl (.mono ⟨fit,rowLe_refl _⟩)
    · exact (exact_inner_capture_of_minimum p a minimum x _).mpr ⟨value,row,comp_refl _⟩

def higherDemands (payload : ArgModel) (inner : Computation) (localRows : Common.Row) (result : Computation) :
    Demands := [(innerArg payload inner localRows,result)]

theorem exact_double_crossing_with_payload (p : Expr s) (a : ArgModel) (minimum : LocalMinimum p a)
    (out : Computation) :
    Typing [] [] (.lam (.app (.var 0) (.lam (.app (.var 0) p)))) out ↔
      ∃ (inner : Computation) (localRows : Common.Row) (result raw : Computation),
        let narrow := Yulang.I146.C701.Covariant.clipped (higherDemands a inner localRows result) raw
        Comp.le Common.model (fnValue narrow (evalRows narrow.2 result) rowEmpty) out := by
  rw [Typing.lam_iff]
  have Q (inner : Computation) (r : Common.Row) (answer : Computation) :=
    all_covariant_demand_models (higherDemands a inner r answer) (fun x => evalRows x.2 answer)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,b,proof,above⟩
    obtain ⟨inner,r,value,fit,upper⟩ := (exact_outer_capture_of_minimum p a minimum x _).mp proof
    have accepted : Yulang.I146.C701.Covariant.satisfies (higherDemands a inner r value) x :=
      fun _ hit => (List.mem_singleton.mp hit).symm ▸ fit
    exact ⟨inner,r,value,(Q inner r value).mp ⟨x,accepted,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,upper,rowLe_refl _⟩) above⟩⟩
  · rintro ⟨inner,r,value,raw,above⟩
    obtain ⟨x,checks,up⟩ := (Q inner r value).mpr ⟨raw,above⟩
    exact ⟨x,evalRows x.2 value,(exact_outer_capture_of_minimum p a minimum x _).mpr
      ⟨inner,r,value,checks _ List.mem_cons_self,comp_refl _⟩,up⟩

def payloadAt (j : Nat) : Shape → Resolved s
  | .root => .var j
  | .literal b => .lit b
  | .pair l r => .pair (payloadAt j l) (payloadAt j r)
  | .variant k a => .variant k (payloadAt j a)

theorem lexical_payload_is_minimum (p : Shape) :
    LocalMinimum (payloadAt (s := s) 1 p).embed (model p) := by
  intro g x out
  induction p generalizing out with
  | root => exact mono_var rfl
  | literal b => exact Typing.lit_iff _ _ _ _
  | pair l r il ir =>
    change Typing [] ([.mono g,.mono x] : List (Binding s))
      (.pair (payloadAt 1 l).embed (payloadAt 1 r).embed) out ↔ _
    rw [Typing.pair_iff]
    constructor
    · rintro ⟨a,b,h,k,above⟩
      have al := (il _).mp h
      have br := (ir _).mp k
      exact le_trans _ (productComp a b) _
        ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨al.1,br.1⟩,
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
        exact le_trans _ (Common.variant tag childValue.1,childValue.2) _
          ⟨(Common.common_variant_iff _ _ _).mpr known.1,known.2⟩ bound
    · intro above
      exact .variant ((ih _).mpr (comp_refl _)) above

def payloadInput (a : Shape) : Input s :=
  ⟨[],[],.lam (.app (.var 0) (.lam (.app (.var 0) (payloadAt 1 a))))⟩

theorem independent_payload_source_models (p : Shape) (out : Computation) :
    Declarative (payloadInput (s := s) p) out ↔
      ∃ (inner : Computation) (localRows : Common.Row) (result raw : Computation),
        let narrow := Yulang.I146.C701.Covariant.clipped (higherDemands (model p) inner localRows result) raw
        Comp.le Common.model (fnValue narrow (evalRows narrow.2 result) rowEmpty) out :=
  exact_double_crossing_with_payload _ _ (lexical_payload_is_minimum p) out

end Yulang.I146.C701.Signed.Higher
