import Goal.Order
import Goal.Intro
import Goal.Apply

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

/-- The constructor determines the literal type; the runtime contents do not. -/
def literalTy (α : Type) : Literal → Ty α .producer
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

/-- A literal generates no unknowns and no inequalities. -/
def literalScheme (value : Literal) : Scheme :=
  ⟨0, [], literalTy (Fin 0) value⟩

/-- Run the checked source elaboration for the supported nonliteral forms. -/
def inferIntro (env : Env) (expr : Expr) : Except InferError Scheme :=
  match Intro.compile env expr with
  | some scheme => .ok scheme
  | none => .error .untypable

def applyInferred : Except InferError Scheme → Except InferError Scheme →
    Except InferError Scheme
  | .ok fn, .ok arg =>
    match Apply.solve fn arg with
    | some out => .ok out
    | none => .error .untypable
  | _, _ => .error .untypable

/-- Executable inference under construction. Literals, variable lookup and
lambda introduction return schemes; application constructs an argument bound
for an available arrow and checks that its resulting scheme has an instance. -/
def infer (env : Env) : Expr → Except InferError Scheme
  | .lit value => .ok (literalScheme value)
  | .app fn arg => applyInferred (infer env fn) (infer env arg)
  | expr => inferIntro env expr

/-- A closed literal scheme has exactly the authored base instance. -/
theorem literal_instance_iff (value : Literal) (out : MonoTy) :
    (literalScheme value).Instance out ↔ out = literalTy Empty value := by
  constructor
  · rintro ⟨assign,_,_,eq⟩
    cases value <;> exact eq.symm
  · rintro rfl
    refine ⟨fun _ i => i.elim0,?_,?_,?_⟩
    · intro i
      exact i.elim0
    · intro b h
      cases h
    · cases value <;> rfl

/-- One literal rule, independent of the caller environment. -/
theorem literal_generated_instance (env : Env) (value : Literal) :
    Typing env (.lit value) (literalTy Empty value) := by
  cases value <;> exact LocalTyping.lit

/-- The actual literal return is inhabited, and every one of its instances
satisfies the unchanged source judgement. -/
theorem literal_return_is_checked (env : Env) (value : Literal) :
    infer env (.lit value) = .ok (literalScheme value) ∧
      (∃ ty, (literalScheme value).Instance ty) ∧
      ∀ ty, (literalScheme value).Instance ty → Typing env (.lit value) ty := by
  refine ⟨rfl,⟨_,(literal_instance_iff value _).mpr rfl⟩,?_⟩
  intro ty got
  rw [(literal_instance_iff value ty).mp got]
  exact literal_generated_instance env value


private def literalLower : (expr : Expr) → {p : Polarity} → Ty Empty p → Prop
  | .lit l, .producer, t => Subtype (literalTy Empty l) t
  | _, _, _ => True

private theorem literal_lower_in_derivation {enums : List EnumDecl} {ctx : List Binding}
    {expr : Expr} {p : Polarity} {t : Ty Empty p} (h : LocalTyping enums ctx expr t) :
    literalLower expr t := by
  apply LocalTyping.rec (motive_1 := fun _ e {_} u _ => literalLower e u)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  · intro ctx value
    cases value <;> exact Order.subtype_refl _
  · intro ctx expr src dst prior sub ih
    cases expr <;> try exact True.intro
    exact Order.subtype_trans ih sub
  · intro ctx expr src dst prior sub ih
    cases expr <;> exact True.intro

/-- The literal result is the base type beneath every declaratively
typed producer result, with the original all-cast-table order. -/
theorem literal_principal_instance (env : Env) (value : Literal) (out : MonoTy)
    (typed : Typing env (.lit value) out) :
    (literalScheme value).Instance (literalTy Empty value) ∧
      Subtype (literalTy Empty value) out :=
  ⟨(literal_instance_iff value _).mpr rfl, literal_lower_in_derivation typed⟩


theorem inferIntro_sound : Sound inferIntro := by
  intro env expr scheme actual
  unfold inferIntro at actual
  cases h : Intro.compile env expr with
  | none => simp [h] at actual
  | some result =>
    simp [h] at actual
    subst scheme
    exact Intro.compile_returns env expr result h

/-- Any successful result of the current executable entry is inhabited, and
all of its instances satisfy the unchanged declarative judgment. This is not
completeness of the partial implementation. -/
theorem implemented_returns_are_sound : Sound infer := by
  intro env expr
  apply Expr.rec (motive_1 := fun e =>
    ∀ scheme, infer env e = .ok scheme →
      (∃ ty, scheme.Instance ty) ∧ ∀ ty, scheme.Instance ty → Typing env e ty)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; exact inferIntro_sound env _ _ (by assumption))
  case lit =>
    intro v scheme actual
    change Except.ok (literalScheme v) = Except.ok scheme at actual
    cases actual
    exact (literal_return_is_checked env v).2
  case app =>
    intro ef ea ifn iarg scheme actual
    cases hf : infer env ef with
    | error error => simp [infer, hf, applyInferred] at actual
    | ok fn =>
      cases ha : infer env ea with
      | error error => simp [infer, hf, ha, applyInferred] at actual
      | ok arg =>
        cases h : Apply.solve fn arg with
        | none => simp [infer, hf, ha, applyInferred, h] at actual
        | some out =>
          simp [infer, hf, ha, applyInferred, h] at actual
          subst scheme
          exact Apply.solve_sound env ef ea fn arg out (ifn fn hf).2 (iarg arg ha).2 h

end Yulang.Goal.Impl
