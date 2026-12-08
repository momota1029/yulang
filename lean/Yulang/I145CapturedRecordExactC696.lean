import Yulang.I145CapturedRecordLowerC696

namespace Yulang.I145.C696.Readback.RecordGap
open Yulang.I144
open CommonEffectRecursiveSource (Typing Binding BindingTyping)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp CompTerm)
open C690.FamilySemantics (le_trans productComp)
open C690.Interface (Typed)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C687
open Yulang.I143.C689
open C692.NestedInhabitation (closedArg handled)
open C693.Structural.RecordGap (raw program nestedRhs result)
open C692.PolyControls (tbl identity sendAST applyLocal)

abbrev Sigs (v : Fin 1 → Common.Ty) := SymbolicTyping.semantics tbl v

def recordPair : Computation :=
  productComp (result (pure (.base .int))) (result (pure (.base .bool)))

def bodyValue (v : Fin 1 → Common.Ty) : Computation := productComp recordPair (handled v)

theorem g_call_lower (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (Binding 1)) (g : Binding 1) (fits : RecordBinding S g)
    (base : Inference.Base) (out : Computation)
    (typed : Typing S (g::Γ) (applyLocal base).embed out) :
    Comp.le Common.model (result (pure (.base base))) out := by
  obtain ⟨a,b,row,fn,arg,upper⟩ := (Typing.app_iff S (g::Γ) (.var 0) (.lit base) out).mp typed
  obtain ⟨q,loc,valid⟩ := (Typing.var_iff S (g::Γ) 0 _).mp fn
  have same : q = g := (Option.some.inj loc).symm
  have record := fits a b row (same ▸ valid)
  have actual := (Typing.lit_iff _ _ _ _).mp arg
  exact le_trans _ _ _ (record_le actual)
    (le_trans _ _ _ record ⟨upper.1,fun j h => upper.2 j (.inr h)⟩)

theorem send_call_lower (v : Fin 1 → Common.Ty) (g f : Binding 1)
    (arg out : Computation)
    (typed : Typing (Sigs v) [g,f,.mono arg] (.app sendAST.embed (.var 2)) out) :
    Comp.le Common.model arg (closedArg v) ∧ Comp.le Common.model (handled v) out := by
  obtain ⟨a,b,row,fn,x,upper⟩ := (Typing.app_iff _ _ sendAST.embed (.var 2) out).mp typed
  have source := (C691.ScopeSupport.closed_env (Sigs v) sendAST rfl [g,f,.mono arg] _).mp fn
  have minimum := (FixedSend.semantic_minimum 71 (v 0) _).mp source
  have relation := arrow_comp_below minimum
  have argLe := (mono_var (i := 2) (v := arg) (out := a) rfl).mp x
  exact ⟨le_trans _ _ _ argLe relation.1,
    le_trans _ _ _ relation.2 ⟨upper.1,fun j seen => upper.2 j (.inr seen)⟩⟩

def core : Yulang.I141.C675.Resolved 1 :=
  .pair (.pair (applyLocal .int) (applyLocal .bool)) (.app sendAST (.var 2))

theorem core_lower (v : Fin 1 → Common.Ty) (g f : Binding 1)
    (fits : RecordBinding (Sigs v) g) (arg out : Computation)
    (typed : Typing (Sigs v) [g,f,.mono arg] core.embed out) :
    Comp.le Common.model arg (closedArg v) ∧ Comp.le Common.model (bodyValue v) out := by
  obtain ⟨lhs,rhs,lt,rt,join⟩ := (Typing.pair_iff (Sigs v) [g,f,.mono arg] _ _ _).mp typed
  obtain ⟨x,y,xt,yt,pair⟩ := (Typing.pair_iff (Sigs v) [g,f,.mono arg] _ _ _).mp lt
  have xb := g_call_lower (Sigs v) [f,.mono arg] g fits .int x xt
  have yb := g_call_lower (Sigs v) [f,.mono arg] g fits .bool y yt
  have minRec : Comp.le Common.model recordPair lhs := le_trans _ _ _ (product_le xb yb) pair
  have send := send_call_lower v g f arg rhs rt
  exact ⟨send.1,le_trans _ _ _ (product_le minRec send.2) join⟩

theorem lambda_pure {S : List CommonEffectRecursiveSource.SemanticSignature}
    {Γ : List (Binding 1)} {b : CommonEffectRecursiveSource.Expr 1} {a : Computation}
    (once : Typing S Γ (.lam b) a) : Typing S Γ (.lam b) (pure a.1) := by
  cases once with
  | lam h below => exact .lam h ⟨below.1,Common.rowEmpty_le _⟩

def secondLet : Yulang.I141.C675.Resolved 1 := .letE nestedRhs core

theorem second_let_lower (v : Fin 1 → Common.Ty) (f : Binding 1)
    (fits : IdentityBinding (Sigs v) f) (arg out : Computation)
    (typed : Typing (Sigs v) [f,.mono arg] secondLet.embed out) :
    Comp.le Common.model arg (closedArg v) ∧ Comp.le Common.model (bodyValue v) out := by
  change Typing (Sigs v) [f,.mono arg] (.letE nestedRhs.embed core.embed) out at typed
  cases typed with
  | letValue _ _ body =>
    exact core_lower v _ f (record_binding_poly (Sigs v) [.mono arg] f fits) arg out body
  | letComputed rhs body order =>
    have min := core_lower v _ f (record_binding_mono (Sigs v) [.mono arg] f fits _ (lambda_pure rhs)) arg _ body
    exact ⟨min.1,le_trans _ _ _ min.2 ⟨order.1,fun j h => order.2 j (.inr h)⟩⟩

def body : Yulang.I141.C675.Resolved 1 := .letE identity secondLet

theorem body_lower (v : Fin 1 → Common.Ty) (arg out : Computation)
    (typed : Typing (Sigs v) [.mono arg] body.embed out) :
    Comp.le Common.model arg (closedArg v) ∧ Comp.le Common.model (bodyValue v) out := by
  change Typing (Sigs v) [.mono arg] (.letE identity.embed secondLet.embed) out at typed
  cases typed with
  | letValue _ _ rest =>
    exact second_let_lower v _ (identity_binding_poly (Sigs v) [.mono arg]) arg out rest
  | letComputed rhs rest order =>
    have min := second_let_lower v _ (identity_binding_mono (Sigs v) [.mono arg] _ (lambda_pure rhs)) arg _ rest
    exact ⟨min.1,le_trans _ _ _ min.2 ⟨order.1,fun j h => order.2 j (.inr h)⟩⟩

/-- Existing ordinary scheme type at a fixed family valuation, with the
same center in argument and result and the unchanged signed operation
effect. Independent source Typing implies full subtyping from this
syntax value, not just that it is one of the source's types. -/
theorem normal_type_principal_in_models (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed program v out ↔ Comp.le Common.model (witnessCode.eval Common.model (slots v)) out := by
  constructor
  · intro typed
    change Typing (Sigs v) [] (.lam body.embed) out at typed
    obtain ⟨x,y,has,above⟩ := (Typing.lam_iff (Sigs v) [] body.embed out).mp typed
    have min := body_lower v x y has
    have least : Comp.le Common.model (witnessCode.eval Common.model (slots v))
          (pure (Comp.arrow Common.model x y)) :=
      ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨min.1.1,min.1.2,min.2.1,min.2.2⟩,
        Common.rowLe_refl _⟩
    exact le_trans _ _ _ least above
  · intro beyond
    exact Yulang.I143.C687.Subsumption.typing (normal_type_is_typed v) beyond

end Yulang.I145.C696.Readback.RecordGap
