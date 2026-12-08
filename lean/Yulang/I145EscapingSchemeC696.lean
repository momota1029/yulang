import Yulang.I145CapturedRecordExactC696

namespace Yulang.I145.C696.Readback.Escaping
open Yulang.I144
open C690.Interface (Typed)
open C690.FamilySemantics (le_trans productComp)
open CommonEffectRecursiveSource (Typing Binding BindingTyping)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp CompTerm)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C687
open Yulang.I143.C689
open C692.PolyControls (tbl identity sendAST escaping)
open C692.NestedInhabitation (closedArg handled send_at_center)
open RecordGap (arrow_comp_below product_le lambda_pure)

abbrev Sigs (v : Fin 1 → Common.Ty) := SymbolicTyping.semantics tbl v

def idValue (argument : Computation) : Computation :=
  pure (Comp.arrow Common.model argument argument)

def bodyVal (v : Fin 1 → Common.Ty) (a : Computation) : Computation :=
  productComp (idValue a) (handled v)

/-- Slot 0 is the symbolic family center; 1 carries the existing operation
row; 2 is a fresh generalized value-and-row parameter of the escaped id. -/
def witnessCode : CompTerm (Fin 3) :=
  ⟨.arrow (.var 0) .empty
    (.pair (.arrow (.var 2) (.var 2) (.var 2) (.var 2)) (.var 0))
    (.join .empty (.var 1)),.empty⟩

def slots (v : Fin 1 → Common.Ty) (a : Computation) : Fin 3 → Computation :=
  Fin.cases (closedArg v) (Fin.cases (handled v) (fun _ => a))

def instanceAt (v : Fin 1 → Common.Ty) (a : Computation) : Computation :=
  witnessCode.eval Common.model (slots v a)

def IdBinding (S : List CommonEffectRecursiveSource.SemanticSignature) (b : Binding 1) : Prop :=
  ∀ c, BindingTyping S b c → ∃ a, Comp.le Common.model (idValue a) c

theorem poly_id (S : List CommonEffectRecursiveSource.SemanticSignature) (Γ : List (Binding 1)) :
    IdBinding S (.poly identity.embed Γ) := by
  intro c h
  obtain ⟨typed,_⟩ := (BindingTyping.poly_iff S Γ identity.embed c).mp h
  obtain ⟨a,below⟩ := (C690.BindingConstructors.identity_scheme S Γ (pure c.1)).mp typed
  exact ⟨a,⟨below.1,Common.rowEmpty_le _⟩⟩

theorem mono_id (S : List CommonEffectRecursiveSource.SemanticSignature) (Γ : List (Binding 1))
    (c : Computation) (typed : Typing S Γ identity.embed c) : IdBinding S (.mono c) := by
  intro out h
  obtain ⟨a,below⟩ := (C690.BindingConstructors.identity_scheme S Γ c).mp typed
  exact ⟨a,le_trans _ _ _ below ((BindingTyping.mono_iff S c out).mp h)⟩

theorem send_call_lower (v : Fin 1 → Common.Ty) (f : Binding 1)
    (arg out : Computation)
    (typed : Typing (Sigs v) [f,.mono arg] (.app sendAST.embed (.var 1)) out) :
    Comp.le Common.model arg (closedArg v) ∧ Comp.le Common.model (handled v) out := by
  obtain ⟨a,b,row,fn,x,upper⟩ := (Typing.app_iff _ _ sendAST.embed (.var 1) out).mp typed
  have source := (C691.ScopeSupport.closed_env (Sigs v) sendAST rfl [f,.mono arg] _).mp fn
  have minimum := (FixedSend.semantic_minimum 71 (v 0) _).mp source
  have relation := arrow_comp_below minimum
  have argLe := (mono_var (i := 1) (v := arg) (out := a) rfl).mp x
  exact ⟨le_trans _ _ _ argLe relation.1,
    le_trans _ _ _ relation.2 ⟨upper.1,fun j seen => upper.2 j (.inr seen)⟩⟩

def core : Yulang.I141.C675.Resolved 1 := .pair (.var 0) (.app sendAST (.var 1))

theorem core_lower (v : Fin 1 → Common.Ty) (f : Binding 1)
    (fits : IdBinding (Sigs v) f) (arg out : Computation)
    (typed : Typing (Sigs v) [f,.mono arg] core.embed out) :
    Comp.le Common.model arg (closedArg v) ∧ ∃ a, Comp.le Common.model (bodyVal v a) out := by
  obtain ⟨left,right,lt,rt,bound⟩ :=
    (Typing.pair_iff (Sigs v) [f,.mono arg] (.var 0) (.app sendAST.embed (.var 1)) out).mp typed
  obtain ⟨g,loc,iter⟩ := (Typing.var_iff _ _ 0 _).mp lt
  have same : g = f := (Option.some.inj loc).symm
  obtain ⟨a,least⟩ := fits left (same ▸ iter)
  have ret := send_call_lower v f arg right rt
  exact ⟨ret.1,a,le_trans _ _ _ (product_le least ret.2) bound⟩

theorem body_lower (v : Fin 1 → Common.Ty) (arg out : Computation)
    (typed : Typing (Sigs v) [.mono arg] (.letE identity.embed core.embed) out) :
    Comp.le Common.model arg (closedArg v) ∧ ∃ a, Comp.le Common.model (bodyVal v a) out := by
  cases typed with
  | letValue _ _ body => exact core_lower v _ (poly_id (Sigs v) [_]) arg out body
  | letComputed rf body bound =>
    obtain ⟨fit,x,least⟩ := core_lower v _ (mono_id (Sigs v) [_] _ (lambda_pure rf)) arg _ body
    exact ⟨fit,x,le_trans _ _ _ least ⟨bound.1,fun j h => bound.2 j (.inr h)⟩⟩

theorem instance_is_typed (v : Fin 1 → Common.Ty) (a : Computation) :
    Typed escaping v (instanceAt v a) := by
  let dom := closedArg v
  let Γ : List (Binding 1) := [.mono dom]
  let Δ : List (Binding 1) := .poly identity.embed Γ :: Γ
  have idT : Typing (Sigs v) Δ (.var 0) (idValue a) :=
    .var rfl (.poly (C691.RemainingBoundary.identity_at a) (Common.rowEmpty_le _))
  have code : Typing (Sigs v) Δ sendAST.embed (FixedSend.minimum 71 (v 0)) :=
    C690.CaptureTransport.closed_weakening (send_at_center v) Δ
  have arg : Typing (Sigs v) Δ (.var 1) dom := .var rfl (.mono (comp_refl _))
  have applied : Typing (Sigs v) Δ (.app sendAST.embed (.var 1)) (handled v) :=
    .app code arg ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  exact .lam (a := dom) (.letValue rfl (C691.RemainingBoundary.identity_at dom)
    (.pair idT applied (comp_refl _))) (comp_refl _)

theorem escaped_id_principal_in_models (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed escaping v out ↔ ∃ a, Comp.le Common.model (instanceAt v a) out := by
  constructor
  · intro typed
    change Typing (Sigs v) [] (.lam (.letE identity.embed core.embed)) out at typed
    obtain ⟨arg,res,inBody,below⟩ := (Typing.lam_iff (Sigs v) [] _ out).mp typed
    obtain ⟨fit,a,least⟩ := body_lower v arg res inBody
    have h : Comp.le Common.model (instanceAt v a) (pure (Comp.arrow Common.model arg res)) :=
      ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨fit.1,fit.2,least.1,least.2⟩,
        Common.rowLe_refl _⟩
    exact ⟨a,le_trans _ _ _ h below⟩
  · rintro ⟨a,h⟩
    exact Subsumption.typing (instance_is_typed v a) h

end Yulang.I145.C696.Readback.Escaping
