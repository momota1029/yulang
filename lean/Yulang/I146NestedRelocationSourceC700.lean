import Yulang.I146OutwardRelocationTrialC700

/-! The relocated example's actual inner argument is a function,
not a value supplied by a fixture. Invert its complete typing family
before using it as an argument to the shared captured function. -/
namespace Yulang.I146.C700.Relocation.Nested

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr Binding SemanticSignature)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (CallArrows conjunction finite_local_call_saturation conjunction_is_lower_for_all)
open Yulang.I146.C699.Local (u resPair resPair_mono)
open Yulang.I146.C699.Local.Seed.Transport (clamp clamp_le_raw raw_le_clamp_of_calls clamp_satisfies_calls
  narrow_captured_call FitsLocal)
open Yulang.I145.C697.Arrow (fnValue evalRows rows_mono arrow_le)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Common (rowEmpty)

theorem application_of_family {W : Type} {S : List SemanticSignature} {Γ : List (Binding s)}
    {f arg : Expr s} {F : Computation} (fn : Minimum S Γ f F)
    (model : W → Computation)
    (known : ∀ out, Typing S Γ arg out ↔ ∃ w, Comp.le Common.model (model w) out) (out : Computation) :
    Typing S Γ (.app f arg) out ↔
      ∃ w a, Common.Subtype F.1 (Comp.arrow Common.model (model w) a) ∧
        Comp.le Common.model (evalRows F.2 a) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨dom,ret,row,ft,atArg,upper⟩
    obtain ⟨w,source⟩ := (known dom).mp atArg
    obtain ⟨a,fx,applied,bound⟩ := (constrain_to_argument F (model w) out).mp
      ⟨dom,ret,row,(fn _).mp ft,source,upper⟩
    exact ⟨w,a,applied.1,le_trans _ _ _ (rows_mono applied.2 (comp_refl _)) bound⟩
  · rintro ⟨w,a,applied,bound⟩
    exact ⟨model w,a,F.2,(fn _).mpr ⟨applied,Common.rowLe_refl _⟩,
      (known _).mpr ⟨w,comp_refl _⟩,bound⟩

def thunk (x c : Computation) (r : Common.Row) : Computation :=
  fnValue (conjunction (CallArrows [(x,c)]),r) (evalRows r c) rowEmpty

theorem thunk_mono {a b : Computation} (h : Comp.le Common.model a b)
    (c : Computation) (r : Common.Row) :
    Comp.le Common.model (thunk a c r) (thunk b c r) := by
  have simpler := (arrow_le b c a c rowEmpty rowEmpty).mpr ⟨h,comp_refl _,Common.rowLe_refl _⟩
  have domain : Common.Subtype (conjunction (CallArrows [(b,c)])) (conjunction (CallArrows [(a,c)])) := by
    change Common.Subtype (.inter (Comp.arrow Common.model b c) .top)
      (.inter (Comp.arrow Common.model a c) .top)
    exact (inter_upper_iff _ _ _).mpr
      ⟨Common.subtype_trans (upper_left _ _) simpler.1,upper_right _ _⟩
  exact (arrow_le _ _ _ _ _ _).mpr ⟨⟨domain,Common.rowLe_refl _⟩,comp_refl _,Common.rowLe_refl _⟩

theorem thunk_models (x f out : Computation) :
    Typing (scopes := 1) [] [.mono x,.mono f] (.lam (.app (.var 0) (.var 1))) out ↔
      ∃ c r, Comp.le Common.model (thunk x c r) out := by
  rw [Typing.lam_iff]
  refine Iff.trans (b := (∃ (r y : Computation),
    (∀ t ∈ CallArrows [(x,r)], Common.Subtype y.1 t) ∧
      Comp.le Common.model (fnValue y (evalRows y.2 r) rowEmpty) out)) ?_
      (finite_local_call_saturation (fun r => [(x,r)]) (fun r e => evalRows e r) out)
  constructor
  · rintro ⟨a,b,inside,up⟩
    obtain ⟨c,test,h⟩ := (exact_call_shape
      (fun _ => mono_var (v := a) (i := 0) rfl)
      (fun _ => mono_var (v := x) (i := 1) rfl) b).mp inside
    refine ⟨c,a,?_,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨comp_refl _,h,Common.rowLe_refl _⟩) up⟩
    intro t m
    exact (List.mem_singleton.mp m).symm ▸ test
  · rintro ⟨c,a,conditions,up⟩
    refine ⟨a,evalRows a.2 c,(exact_call_shape
      (fun _ => mono_var (v := a) (i := 0) rfl)
      (fun _ => mono_var (v := x) (i := 1) rfl) _).mpr ?_,up⟩
    exact ⟨c,conditions _ List.mem_cons_self,comp_refl _⟩

def innerResult (x p q : Computation) (r : Common.Row) :=
  resPair (evalRows x.2 p) (evalRows r q)

def kept (raw p q : Computation) (r : Common.Row) :=
  let x := clamp raw [(u,p)]
  fnValue x (innerResult x p q r) rowEmpty

theorem inner_obligations (f x out : Computation) :
    Typing (scopes := 1) [] [.mono x,.mono f]
      (.pair (.app (.var 0) (.lit .unit))
        (.app (.var 1) (.lam (.app (.var 0) (.var 1))))) out ↔
    ∃ p c e q, Common.Subtype x.1 (Comp.arrow Common.model u p) ∧
      Common.Subtype f.1 (Comp.arrow Common.model (thunk x c e) q) ∧
      Comp.le Common.model (innerResult x p q f.2) out := by
  rw [Typing.pair_iff]
  let lens (o : Computation) :=
    application_of_family (fun _ => mono_var (v := f) (i := 1) rfl)
      (fun k : Computation × Common.Row => thunk x k.1 k.2)
      (fun t => (thunk_models x f t).trans
        ⟨fun ⟨c,e,h⟩ => ⟨(c,e),h⟩,fun ⟨k,h⟩ => ⟨k.1,k.2,h⟩⟩) o
  constructor
  · rintro ⟨l,r,ta,tb,up⟩
    obtain ⟨p,xCall,lw⟩ := (exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl)
      (fun o => Typing.lit_iff _ _ _ o) l).mp ta
    obtain ⟨w,q,fCall,rw⟩ := (lens r).mp tb
    exact ⟨p,w.1,w.2,q,xCall,fCall,le_trans _ _ _ (resPair_mono lw rw) up⟩
  · rintro ⟨p,c,e,q,xCall,fCall,up⟩
    refine ⟨evalRows x.2 p,evalRows f.2 q,?_,(lens _).mpr ⟨(c,e),q,fCall,comp_refl _⟩,up⟩
    exact (exact_call_shape (fun _ => mono_var (v := x) (i := 0) rfl)
      (fun o => Typing.lit_iff _ _ _ o) _).mpr ⟨p,xCall,comp_refl _⟩

theorem captured_lambda_models (f out : Computation) :
    Typing (scopes := 1) [] [.mono f]
      (.lam (.pair (.app (.var 0) (.lit .unit))
        (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))) out ↔
    ∃ raw p c e q,
      Common.Subtype f.1 (Comp.arrow Common.model (thunk (clamp raw [(u,p)]) c e) q) ∧
      Comp.le Common.model (kept raw p q f.2) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨x,inside,hd,up⟩
    obtain ⟨p,c,e,q,ready,call,below⟩ := (inner_obligations f x inside).mp hd
    have fit : FitsLocal x [(u,p)] := by
      intro t mem
      exact (List.mem_singleton.mp mem).symm ▸ ready
    have moved := narrow_captured_call (thunk_mono (clamp_le_raw x [(u,p)]) c e) call
    exact ⟨x,p,c,e,q,moved,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨raw_le_clamp_of_calls x [(u,p)] fit,below,Common.rowLe_refl _⟩) up⟩
  · rintro ⟨raw,p,c,e,q,read,up⟩
    let x := clamp raw [(u,p)]
    exact ⟨x,innerResult x p q f.2,(inner_obligations f x _).mpr
      ⟨p,c,e,q,clamp_satisfies_calls raw [(u,p)] u p List.mem_cons_self,read,comp_refl _⟩,up⟩

end Yulang.I146.C700.Relocation.Nested
