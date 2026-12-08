import Yulang.I145ExistingShapeWitnessC696

namespace Yulang.I145.C696.Readback.RecordGap
open Yulang.I144
open CommonEffectRecursiveSource (Binding Typing BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans productComp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C687.Subsumption (typing)
open C693.Structural.RecordGap (nestedRhs result)
open C692.PolyControls (identity)

def arrowComp (a b : Computation) (r : Common.Row) : Computation :=
  (Comp.arrow Common.model a b,r)

theorem arrow_comp_below {a b x y : Computation} {r q : Common.Row}
    (h : Comp.le Common.model (arrowComp a b r) (arrowComp x y q)) :
    Comp.le Common.model x a ∧ Comp.le Common.model b y := by
  have fields := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h.1
  exact ⟨⟨fields.1,fields.2.1⟩,⟨fields.2.2.1,fields.2.2.2⟩⟩

theorem product_le {a b p q : Computation} (one : Comp.le Common.model a p) (two : Comp.le Common.model b q) :
    Comp.le Common.model (productComp a b) (productComp p q) :=
  ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨one.1,two.1⟩,
    fun j h => h.elim (fun k => .inl (one.2 j k)) (fun k => .inr (two.2 j k))⟩

theorem record_le {a b : Computation} (h : Comp.le Common.model a b) :
    Comp.le Common.model (result a) (result b) :=
  ⟨Common.common_record_mono _ h.1 (Common.subtype_refl _),h.2⟩

def IdentityBinding (S : List SemanticSignature) (x : Binding 1) : Prop :=
  ∀ a b r, BindingTyping S x (arrowComp a b r) → Comp.le Common.model a b

theorem identity_arrow_lower (S : List SemanticSignature) (Γ : List (Binding 1)) (a b : Computation)
    (r : Common.Row) (given : Typing S Γ identity.embed (arrowComp a b r)) :
    Comp.le Common.model a b := by
  change Typing S Γ (.lam (.var 0)) (arrowComp a b r) at given
  obtain ⟨x,y,body,arrowBelow⟩ := (Typing.lam_iff S Γ _ _).mp given
  have varBelow := (mono_var (i := 0) (v := x) (out := y) rfl).mp body
  have bounds := arrow_comp_below arrowBelow
  exact le_trans _ _ _ bounds.1 (le_trans _ _ _ varBelow bounds.2)

theorem identity_binding_poly (S : List SemanticSignature) (Γ : List (Binding 1)) :
    IdentityBinding S (.poly identity.embed Γ) := by
  intro a b r h
  have poly := (BindingTyping.poly_iff S Γ identity.embed _).mp h
  exact identity_arrow_lower S Γ a b Common.rowEmpty poly.1

theorem identity_binding_mono (S : List SemanticSignature) (Γ : List (Binding 1)) (c : Computation)
    (typed : Typing S Γ identity.embed c) : IdentityBinding S (.mono c) := by
  intro a b r h
  exact identity_arrow_lower S Γ a b r (typing typed ((BindingTyping.mono_iff S c _).mp h))

def RecordBinding (S : List SemanticSignature) (x : Binding 1) : Prop :=
  ∀ a b r, BindingTyping S x (arrowComp a b r) → Comp.le Common.model (result a) b

theorem record_arrow_lower (S : List SemanticSignature) (Γ : List (Binding 1))
    (f : Binding 1) (good : IdentityBinding S f) (a b : Computation) (r : Common.Row)
    (given : Typing S (f :: Γ) nestedRhs.embed (arrowComp a b r)) :
    Comp.le Common.model (result a) b := by
  change Typing S (f::Γ) (.lam (.record 17 (.app (.var 1) (.var 0)) .emptyRecord)) _ at given
  obtain ⟨x,y,body,arrowBelow⟩ := (Typing.lam_iff S _ _ _).mp given
  have bounds := arrow_comp_below arrowBelow
  obtain ⟨value,tail,appT,nilT,_,recordBound⟩ := (Typing.record_iff S _ 17 _ _ y).mp body
  obtain ⟨inA,outB,calleeRow,fn,arg,appBound⟩ := (Typing.app_iff S _ _ _ value).mp appT
  have varT := (mono_var (i := 0) (v := x) (out := inA) rfl).mp arg
  have fnT : BindingTyping S f (arrowComp inA outB calleeRow) := by
    obtain ⟨b,loc,h⟩ := (Typing.var_iff S _ 1 _).mp fn
    have same : b = f := (Option.some.inj loc).symm
    exact same ▸ h
  have up : Comp.le Common.model x value := by
    have vb := good inA outB calleeRow fnT
    refine le_trans _ _ _ varT (le_trans _ _ _ vb ⟨appBound.1,?_⟩)
    exact fun k h => appBound.2 k (.inr h)
  have tailBound := (Typing.emptyRecord_iff S _ tail).mp nilT
  have whole : Comp.le Common.model (result x) y := by
    refine ⟨Common.subtype_trans (Common.common_record_mono _ up.1 tailBound.1) recordBound.1,?_⟩
    exact fun j h => recordBound.2 j (.inl (up.2 j h))
  exact le_trans _ _ _ (record_le bounds.1) (le_trans _ _ _ whole bounds.2)

theorem record_binding_poly (S : List SemanticSignature) (Γ : List (Binding 1))
    (f : Binding 1) (good : IdentityBinding S f) :
    RecordBinding S (.poly nestedRhs.embed (f :: Γ)) := by
  intro a b r h
  exact record_arrow_lower S Γ f good a b Common.rowEmpty
    ((BindingTyping.poly_iff S (f::Γ) nestedRhs.embed _).mp h).1

theorem record_binding_mono (S : List SemanticSignature) (Γ : List (Binding 1))
    (f : Binding 1) (good : IdentityBinding S f) (c : Computation)
    (typed : Typing S (f::Γ) nestedRhs.embed c) :
    RecordBinding S (.mono c) := by
  intro a b r h
  exact record_arrow_lower S Γ f good a b r (typing typed ((BindingTyping.mono_iff S c _).mp h))

end Yulang.I145.C696.Readback.RecordGap
