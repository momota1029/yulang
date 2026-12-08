import Goal.Order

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

/-- Inference under construction. Literal leaves now succeed with a
closed scheme. The remaining source rules still need implementation. -/
def infer (_env : Env) : Expr → Except InferError Scheme
  | .lit value => .ok (literalScheme value)
  | _ => .error .untypable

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


/-- Soundness of the current partial implementation: its only success
branch is the literal rule. This says nothing about missing branches. -/
theorem implemented_literal_returns_are_sound : Sound infer := by
  intro env expr scheme actual
  cases expr <;> try cases actual
  case lit value =>
    exact (literal_return_is_checked env value).2

end Yulang.Goal.Impl
