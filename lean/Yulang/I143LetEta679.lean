import Yulang.I142ResolvedCore677

/-! Let-eta is checked against independent typing. This is not a rule
pushing a choice through a rigid universal, and it retains all effects
of evaluating the bound expression. -/
namespace Yulang.I143.C679.LetEta

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing BindingTyping Binding Expr SemanticSignature)

variable {s : Nat} {sigs : List SemanticSignature} {Γ : List (Binding s)}
variable {a b c : Computation} {expr : Expr s}

def pure (t : Common.Ty) : Computation := Comp.pure Common.model t

theorem comp_trans (a b c : Computation) (first : Comp.le Common.model a b)
    (last : Comp.le Common.model b c) : Comp.le Common.model a c :=
  ⟨Common.subtype_trans first.1 last.1,Common.rowLe_trans first.2 last.2⟩

theorem comp_refl (a : Computation) : Comp.le Common.model a a :=
  ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

theorem widen (h : Typing sigs Γ expr a) (le : Comp.le Common.model a b) :
    Typing sigs Γ expr b := by
  refine Typing.rec
    (motive_1 := fun Γ e x _ => ∀ y, Comp.le Common.model x y → Typing sigs Γ e y)
    (motive_2 := fun binding x _ => ∀ y, Comp.le Common.model x y → BindingTyping sigs binding y)
    ?var ?lit ?lam ?app ?letValue ?letComputed ?branch ?pair ?fst ?snd ?emptyRecord ?record
    ?recordDefault ?field ?variant ?request ?boundary ?handler ?multiHandler ?partialHandler
    ?mono ?poly ?signature h b le
  case var =>
    intros
    rename_i found _ ih _ up
    exact .var found (ih _ up)
  case lit =>
    intros
    exact .lit (comp_trans _ _ _ (by assumption) (by assumption))
  case lam =>
    intros
    exact .lam (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case app =>
    intros
    exact .app (by assumption) (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case letValue =>
    intros
    rename_i isValue hv _ _ ih _ up
    exact .letValue isValue hv (ih _ up)
  case letComputed =>
    intros
    exact .letComputed (by assumption) (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case branch =>
    intros
    exact .branch (by assumption) (by assumption) (by assumption)
      (comp_trans _ _ _ (by assumption) (by assumption))
  case pair =>
    intros
    rename_i hp hq le _ _ _ up
    exact .pair hp hq (comp_trans _ _ _ le up)
  case fst =>
    intros
    exact .fst (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case snd =>
    intros
    exact .snd (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case emptyRecord =>
    intros
    exact .emptyRecord (comp_trans _ _ _ (by assumption) (by assumption))
  case record =>
    intros
    rename_i hp hq width le _ _ _ up
    exact .record hp hq width (comp_trans _ _ _ le up)
  case recordDefault =>
    intros
    rename_i hp hq width le _ _ _ up
    exact .recordDefault hp hq width (comp_trans _ _ _ le up)
  case field =>
    intros
    exact .field (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case variant =>
    intros
    exact .variant (by assumption) (comp_trans _ _ _ (by assumption) (by assumption))
  case request =>
    intros
    rename_i found ht ht' hr _ _ up
    exact .request found ht (Common.subtype_trans ht' up.1) (Common.rowLe_trans hr up.2)
  case boundary =>
    intros
    rename_i ht ht' hr _ _ up
    exact .boundary ht (Common.subtype_trans ht' up.1) (Common.rowLe_trans hr up.2)
  case handler =>
    intros
    rename_i found allowed hx hv ho ht hr _ _ _ _ up
    exact .handler found allowed hx hv ho (fun ls => Common.subtype_trans (ht ls) up.1)
      (fun ls => Common.rowLe_trans (hr ls) up.2)
  case multiHandler =>
    intros
    rename_i found allowed hx hv ho ht hr arms _ _ _ _ up
    exact .multiHandler found allowed hx hv ho (Common.subtype_trans ht up.1)
      (Common.rowLe_trans hr up.2) (fun i ls => comp_trans _ _ _ (arms i ls) up)
  case partialHandler =>
    intros
    rename_i found allowed hx hv ho ht hr arms _ _ _ _ up
    exact .partialHandler found allowed hx hv ho (Common.subtype_trans ht up.1)
      (Common.rowLe_trans hr up.2) (fun i ls => comp_trans _ _ _ (arms i ls) up)
  case mono =>
    intros
    exact .mono (comp_trans _ _ _ (by assumption) (by assumption))
  case poly =>
    intros
    rename_i _ hr ih _ up
    exact .poly (ih _ ⟨up.1,Common.rowLe_refl _⟩) (Common.rowLe_trans hr up.2)
  case signature =>
    intros
    exact .signature (comp_trans _ _ _ (by assumption) (by assumption))

theorem let_eta (sig : List SemanticSignature) (Γ : List (Binding s)) (v : Expr s) (out : Computation) :
    Typing sig Γ (.letE v (.var 0)) out ↔ Typing sig Γ v out := by
  constructor
  · intro typed
    cases typed with
    | letValue _ _ used =>
      cases used with
      | var found got =>
        have same := Option.some.inj found
        cases same
        cases got with
        | poly hv _ => exact widen hv ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩
    | letComputed hv used upper =>
      cases used with
      | var found got =>
        have same := Option.some.inj found
        cases same
        cases got with
        | mono le =>
          refine widen hv ⟨Common.subtype_trans le.1 upper.1,?_⟩
          exact fun o ho => upper.2 o (Or.inl ho)
  · intro hv
    refine .letComputed (a := out) (b := pure out.1) hv (.var rfl (.mono (comp_refl _))) ?_
    exact ⟨Common.subtype_refl _, fun o h => h.elim id False.elim⟩

open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)

def arm : Resolved s → Resolved s
  | .letE v (.var 0) => v
  | e => e

theorem arm_exact (body : Resolved s) (sigs : List SemanticSignature) (env : List (Binding s))
    (out : Computation) :
    Typing sigs env (arm body).embed out ↔ Typing sigs env body.embed out := by
  unfold arm
  split
  · exact (let_eta _ _ _ _).symm
  · rfl

/-- This recognizer only rewrites the handler's operation arm and neither
looks at nor duplicates the action or return expression. -/
def input : Input s → Input s
  | ⟨d,e,.handler allowed op action ret body⟩ => ⟨d,e,.handler allowed op action ret (arm body)⟩
  | x => x

theorem input_admissible (i : Input s) : (input i).Admissible ↔ i.Admissible := by
  unfold input
  split <;> rfl

theorem input_exact (i : Input s) (out : Computation) : Declarative (input i) out ↔ Declarative i out := by
  unfold input
  split
  next d e allowed op action ret body =>
    simp only [Declarative,Resolved.embed,Typing.handler_iff]
    constructor <;>
      rintro ⟨signature,found,permitted,actual,returned,ht,hr,arms⟩ <;>
      refine ⟨signature,found,permitted,actual,returned,ht,hr,?_⟩
    · intro ls
      obtain ⟨val,h,sub,row⟩ := arms ls
      exact ⟨val,(arm_exact _ _ _ _).mp h,sub,row⟩
    · intro ls
      obtain ⟨val,h,sub,row⟩ := arms ls
      exact ⟨val,(arm_exact _ _ _ _).mpr h,sub,row⟩
  next => rfl

end Yulang.I143.C679.LetEta
