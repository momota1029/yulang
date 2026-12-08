import Goal.Order
import Goal.Intro
import Goal.Apply
import Goal.LexicalWitness
import Goal.MonomorphicCtor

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

def inferCtor (env : Env) (family tag : Nat) : Except InferError Scheme :=
  match MonomorphicCtor.emit env family tag with
  | some scheme => .ok scheme
  | none => .error .untypable

/-- Executable inference under construction. Literals, variable lookup and
lambda introduction return schemes; application constructs an argument bound
for an available arrow and checks that its resulting scheme has an instance. -/
def inferFast (env : Env) : Expr → Except InferError Scheme
  | .lit value => .ok (literalScheme value)
  | .app fn arg => applyInferred (inferFast env fn) (inferFast env arg)
  | .ctor family tag => inferCtor env family tag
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
    inferFast env (.lit value) = .ok (literalScheme value) ∧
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
theorem fast_returns_are_sound : Sound inferFast := by
  intro env expr
  apply Expr.rec (motive_1 := fun e =>
    ∀ scheme, inferFast env e = .ok scheme →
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
  case ctor =>
    intro family tag scheme actual
    cases found : MonomorphicCtor.emit env family tag with
    | none => simp [inferFast,inferCtor,found] at actual
    | some ctorScheme =>
      simp [inferFast,inferCtor,found] at actual
      subst scheme
      exact MonomorphicCtor.emit_sound env family tag ctorScheme found
  case app =>
    intro ef ea ifn iarg scheme actual
    cases hf : inferFast env ef with
    | error error => simp [inferFast, hf, applyInferred] at actual
    | ok fn =>
      cases ha : inferFast env ea with
      | error error => simp [inferFast, hf, ha, applyInferred] at actual
      | ok arg =>
        cases h : Apply.solve fn arg with
        | none => simp [inferFast, hf, ha, applyInferred, h] at actual
        | some out =>
          simp [inferFast, hf, ha, applyInferred, h] at actual
          subst scheme
          exact Apply.solve_sound env ef ea fn arg out (ifn fn hf).2 (iarg arg ha).2 h

/-- The fixed public entry: use the already checked fast inference cases,
then try the source-generated lexical packet with a validated finite witness.
Both branches return a whole scheme, never just the proposed model. -/
def infer (env : Env) (expr : Expr) : Except InferError Scheme :=
  match inferFast env expr with
  | .ok result => .ok result
  | .error _ =>
    match LexicalWitness.run env expr with
    | some scheme => .ok scheme
    | none => .error .untypable

theorem implemented_returns_are_sound : Sound infer := by
  intro env expr scheme actual
  unfold infer at actual
  cases fast : inferFast env expr with
  | ok result =>
    simp [fast] at actual
    subst scheme
    exact fast_returns_are_sound env expr result fast
  | error why =>
    cases lex : LexicalWitness.run env expr with
    | none => simp [fast,lex] at actual
    | some result =>
      simp [fast,lex] at actual
      subst scheme
      exact LexicalWitness.run_sound env expr result lex

theorem complete_on_constructor (env : Env) (family tag : Nat) (out : MonoTy)
    (typed : Typing env (.ctor family tag) out) :
    ∃ scheme, infer env (.ctor family tag) = .ok scheme := by
  obtain ⟨s,declared⟩ := MonomorphicCtor.emit_complete env family tag out typed
  exact ⟨s,by simp [infer,inferFast,inferCtor,declared]⟩

end Yulang.Goal.Impl
