import Yulang.I143NestedResume682

/-! Independent characterization of the exact handler family, while
leaving the operation's source response arbitrary. No claim about
other ASTs follows from this inversion. -/
namespace Yulang.I143.C682.Actual

open Yulang.I143.C679
open Yulang.I143.C680
open FreeAxisFamily (localTy boolTy unitTy ar row retTy action residual_empty)
open LetEta (comp_refl pure)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp TyTerm)
open Yulang.I142.C677 (Input Declarative infer)

abbrev Response := TyTerm (Empty ⊕ Fin 2)

def decl (key : Nat) (response : Response) : Declaration Empty :=
  ⟨2,key,[],localTy 0,response⟩

def signature (key : Nat) (response : Response) :=
  CommonEffectDeclarationInterpretation.interpret Empty.elim (decl key response)

def input (key : Nat) (response : Response) : Input 1 :=
  ⟨[decl key response],[],.handler .all 0
    (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)⟩

def continuation (key : Nat) (response : Response) (ls : Fin 2 → Common.Ty) : Common.Ty :=
  Comp.arrow Common.model (pure ((signature key response).output ls)) (action key)

theorem action_least (key : Nat) (response : Response) (out : Computation)
    (typed : Typing [signature key response] ([] : List (Binding 1))
      (.letE (.request 0 (.lit .bool)) (.lit .unit)) out) :
    Comp.le Common.model (action key) out := by
  cases typed with
  | letValue yes _ _ => cases yes
  | letComputed request body holds =>
    cases body with
    | lit lit =>
      refine ⟨Common.subtype_trans lit.1 holds.1,?_⟩
      intro o member
      cases request with
      | request found payload under extra =>
        obtain rfl := (Option.some.inj found).symm
        exact holds.2 o (Or.inl (extra o (Or.inr (Or.inl member))))

theorem action_typed (key : Nat) (response : Response) :
    Typing [signature key response] ([] : List (Binding 1))
      (.letE (.request 0 (.lit .bool)) (.lit .unit)) (action key) := by
  let sig := signature key response
  let ls : Fin sig.locals → Common.Ty := fun _ => boolTy
  refine .letComputed (a := (sig.output ls,row key)) (b := pure unitTy)
    ?_ (.lit (comp_refl _)) ?_
  · refine .request (signature := sig) (locals := ls) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
    intro o member
    exact member.elim False.elim (fun h => h.elim id False.elim)
  · exact ⟨Common.subtype_refl _,fun _ h => h.elim id False.elim⟩

theorem family (key : Nat) (response : Response) (out : Computation) :
    Declarative (input key response) out ↔
      ∀ ls : Fin 2 → Common.Ty, Common.Subtype (continuation key response ls) out.1 := by
  change Typing [signature key response] ([] : List (Binding 1))
    (.handler .all 0 (.letE (.request 0 (.lit .bool)) (.lit .unit))
      (.lam (.lit .unit)) (.var 1)) out ↔ _
  constructor
  · intro h ls
    obtain ⟨s,found,_,act,ret,actTyped,_,arms⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj found).symm
    have least := action_least key response act actTyped
    obtain ⟨_,typed,upper,_⟩ := arms ls
    have lower := (PurePairLet.mono_var (i := 1) rfl).mp typed
    have a : Common.Subtype (continuation key response ls)
        (Comp.arrow Common.model (pure ((signature key response).output ls)) act) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,least.1,least.2⟩
    exact Common.subtype_trans a (Common.subtype_trans lower.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2)
  · intro every
    let op (ls : Fin (signature key response).locals → Common.Ty) := pure (continuation key response ls)
    refine .handler (signature := signature key response) (operated := op) rfl rfl (action_typed key response)
      (.lam (a := pure .top) (b := (unitTy,row key))
        (.lit ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩) (comp_refl (pure (retTy key)))) ?_ ?_ ?_
    · intro ls
      exact .var rfl (.mono (comp_refl _))
    · intro ls
      have ret : Common.Subtype (retTy key) (op ls).1 :=
        ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.subtype_top _) (Common.subtype_refl _)
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_trans ret (every ls),every ls⟩
    · intro ls o h
      rcases h with closed | returned | operated
      · exact False.elim (residual_empty key o closed)
      · exact returned.elim
      · exact operated.elim

def templateLeast (key : Nat) (p : NestedRewrite.Shape 2 Empty) : Computation :=
  (Common.arrow (NestedEnvelope.extreme false (p.denote Empty.elim))
    Common.rowEmpty unitTy (row key),Common.rowEmpty)

theorem template_exact (key : Nat) (p : NestedRewrite.Shape 2 Empty) (out : Computation) :
    Declarative (input key p.encode) out ↔ Comp.le Common.model (templateLeast key p) out := by
  refine (family key p.encode out).trans ?_
  unfold continuation Comp.arrow LetEta.pure action
  have output_exact (ls : Fin 2 → Common.Ty) :
      (signature key p.encode).output ls = NestedEnvelope.eval ls (p.denote Empty.elim) :=
    p.encode_exact Empty.elim ls
  simp only [output_exact]
  exact (NestedEnvelope.concrete_outer_least _ _ _ _ _).trans
    ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

def deeper : Response :=
  ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) (localTy 1)

def actual : Input 1 := input 31 deeper
def shape : NestedEnvelope.Template (Fin 2) :=
  let e := Common.rowEmpty
  .fn (.fn (.fn (.hole 0) e (.hole 0) e) e (.hole 0) e) e (.hole 1) e

def least (key : Nat) : Computation :=
  (Common.arrow (NestedEnvelope.extreme false shape) Common.rowEmpty unitTy (row key),Common.rowEmpty)

theorem least_exact (key : Nat) (out : Computation) :
    Declarative (input key deeper) out ↔ Comp.le Common.model (least key) out := by
  refine (family key deeper out).trans ?_
  change (∀ ls, Common.Subtype (Common.arrow (NestedEnvelope.eval ls shape)
    Common.rowEmpty unitTy (row key)) out.1) ↔ _
  exact (NestedEnvelope.concrete_outer_least _ _ _ _ _).trans
    ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

theorem actual_admissible : actual.Admissible := ⟨rfl,by simp [actual,input,decl]⟩

theorem typed_least : Declarative actual (least 31) :=
  (least_exact 31 _).mpr (comp_refl _)

theorem typed_top : Declarative actual (.top,Common.rowEmpty) :=
  (least_exact 31 _).mpr ⟨CommonEffectTypeNormalisation.subtype_top _,Common.rowEmpty_le _⟩

end Yulang.I143.C682.Actual
