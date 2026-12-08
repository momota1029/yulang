import Yulang.I144TiedPrivateRelayC693

/-! A syntactically certified uniform inclusion between authored type
annotations. It runs before semantic valuation, never binds a chosen
solver answer, and only claims soundness (not complete type inclusion). -/
namespace Yulang.I144.C693.GenericFamily
open Core.PresenceGeneration (TyTerm RowTerm Comp)
open CommonEffectRequestGeneration (Computation localEnv)

inductive Uniform : TyTerm α → TyTerm α → Type where
  | identical (a : TyTerm α) : Uniform a a
  | bottom (a : TyTerm α) : Uniform .bottom a
  | top (a : TyTerm α) : Uniform a .top
  | unionSource : Uniform a c → Uniform b c → Uniform (.union a b) c
  | unionLeft : Uniform a b → Uniform a (.union b c)
  | unionRight : Uniform a c → Uniform a (.union b c)
  | interTarget : Uniform a b → Uniform a c → Uniform a (.inter b c)
  | pair : Uniform a x → Uniform b y → Uniform (.pair a b) (.pair x y)
  | variant : Uniform a b → Uniform (.variant tag a) (.variant tag b)
  | record : Uniform a c → Uniform b d → Uniform (.record tag a b) (.record tag c d)
  | emptyWidth : Uniform .exactEmpty .emptyRecord
  | recordWidth : Uniform (.record tag a b) .emptyRecord
  | arrow : Uniform c a → Uniform b d → Uniform (.arrow a r b q) (.arrow c r d q)

theorem record_width (label : Nat) (a b : Common.Ty) :
    Common.Subtype (Common.model.record label a b) Common.emptyRecord := by
  change Common.Subtype (Common.record label a b) Common.emptyRecord
  intro depth
  apply (CommonFinite.producerLe_iff_probe _ _).mpr
  intro rank env observation accepted
  cases rank <;> cases observation <;>
    simp_all [Common.observeTy,Common.record,Common.emptyRecord,CommonSyntax.Layer.evalAt,
      CommonFinite.ProbeAt,CommonFinite.ProbeStep,CommonFinite.MaskedProbeStep]

theorem uniform_sound (a b : TyTerm α) (u : Uniform a b) (v : α → Computation) :
    Common.Subtype (a.eval Common.model v) (b.eval Common.model v) := by
  induction u with
  | identical a => exact Common.subtype_refl _
  | bottom a => exact CommonEffectTypeNormalisation.bottom_subtype _
  | top a => exact CommonEffectTypeNormalisation.subtype_top _
  | unionSource x y hx hy => exact (Common.common_union_is_join _ _ _).mpr ⟨hx,hy⟩
  | unionLeft w ih => exact Common.subtype_trans ih (fun _ => CommonFinite.producerLe_union_left _ _)
  | unionRight w ih => exact Common.subtype_trans ih (fun _ => CommonFinite.producerLe_union_right _ _)
  | interTarget x y hx hy => exact (Common.common_inter_is_meet _ _ _).mpr ⟨hx,hy⟩
  | pair x y hx hy => exact (Common.common_pair_iff _ _ _ _).mpr ⟨hx,hy⟩
  | variant x hx => exact (Common.common_variant_iff _ _ _).mpr hx
  | record x y hx hy => exact Common.common_record_mono _ hx hy
  | emptyWidth => exact Common.exactEmpty_below_width
  | recordWidth => exact record_width _ _ _
  | arrow x y hx hy =>
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨hx,Common.rowLe_refl _,hy,Common.rowLe_refl _⟩

def checkUniform [DecidableEq α] (a b : TyTerm α) : Option (Uniform a b) :=
  if h : a = b then some (h ▸ Uniform.identical a)
  else
    match a,b with
    | .bottom,b => some (.bottom b)
    | a,.top => some (.top a)
    | .union a b,c => do return .unionSource (← checkUniform a c) (← checkUniform b c)
    | a,.union b c => ((checkUniform a b).map Uniform.unionLeft).orElse fun _ => (checkUniform a c).map Uniform.unionRight
    | a,.inter b c => do return .interTarget (← checkUniform a b) (← checkUniform a c)
    | .pair a b,.pair c d => do return .pair (← checkUniform a c) (← checkUniform b d)
    | .variant k a,.variant l b =>
      if h : k = l then h ▸ (checkUniform a b).map Uniform.variant else none
    | .record k a b,.record l c d =>
      if h : k = l then h ▸ (do return Uniform.record (← checkUniform a c) (← checkUniform b d))
      else none
    | .exactEmpty,.emptyRecord => some .emptyWidth
    | .record _ _ _,.emptyRecord => some .recordWidth
    | .arrow a r b q,.arrow c u d v =>
      if hr : r = u then
        if hq : q = v then hr ▸ hq ▸ (do return Uniform.arrow (← checkUniform c a) (← checkUniform b d))
        else none
      else none
    | _,_ => none
termination_by sizeOf a + sizeOf b

def structurallyIncluded (arg result : Centre n m) : Bool :=
  match arg,result with
  | .authored a,.authored b => (checkUniform a b).isSome
  | _,_ => tied arg result

theorem structurally_included_sound (arg result : Centre n m) (h : structurallyIncluded arg result = true)
    (v : Fin n → Common.Ty) (locals : Fin m → Common.Ty) :
    Common.Subtype (arg.eval v locals) (result.eval v locals) := by
  cases arg <;> cases result <;> simp only [structurallyIncluded,tied,Bool.false_eq_true] at h
  all_goals try contradiction
  · rename_i i j
    obtain rfl : i = j := of_decide_eq_true h
    exact Common.subtype_refl _
  · rename_i a b
    cases e : checkUniform a b with
    | none => simp [e] at h
    | some wit => exact uniform_sound a b wit (localEnv Empty.elim locals)

open CommonEffectRecursiveSource (Binding)
open C690.HandlerComposition (operation)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

def subtypeRelaySite (r : Decl n) (h : structurallyIncluded r.arg r.result = true)
    (v : Fin n → Common.Ty) (l : Fin r.locals → Common.Ty) (Γ : List (Binding s)) (input : Computation) :
    RelayScope.Site (operation Γ (r.interpret v) l input) 0 input :=
  { payload := r.arg.eval v l
    domain := r.result.eval v l
    admits := structurally_included_sound r.arg r.result h v l
    valueSlot := rfl
    callSlot := rfl }

def subtypeRelayCertificate {table : List (Decl n)} (r : Decl n) (arm : Resolved s)
    (inc : structurallyIncluded r.arg r.result = true)
    (keep : RelayScope.allows (RelayScope.mask 0) 0 arm = true) : ArmCertificate table r arm :=
  ⟨defaultLocals r,fun v Γ input locals out h =>
    let left := subtypeRelaySite r inc v (defaultLocals r) Γ input
    let right := subtypeRelaySite r inc v locals Γ input
    (RelayScope.transport _ arm _ _ (RelayScope.mask 0) 0 input left right keep
      (RelayScope.shared_outer _ Γ _ _ _ _) out).mp h⟩

def discoverPlus {table : List (Decl n)} (r : Decl n) (arm : Resolved s) : Option (ArmCertificate table r arm) :=
  (discover (table := table) r arm).orElse fun _ =>
    if keep : RelayScope.allows (RelayScope.mask 0) 0 arm = true then
      if inc : structurallyIncluded r.arg r.result = true then some (subtypeRelayCertificate r arm inc keep)
      else none
    else none

end Yulang.I144.C693.GenericFamily
