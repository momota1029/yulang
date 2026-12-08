import Goal.Intro
import Goal.Order

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MonomorphicCtor

def closedType (family : Nat) (payload : List (AnnotationTy Empty)) : MonoTy :=
  payload.foldr (fun arg result => Ty.arrow (p := .producer) (arg.toTy .demand) result)
    (.nominal family)

def schemeOf (family : Nat) (payload : List (AnnotationTy Empty)) : Scheme :=
  ⟨0,[],(closedType family payload).subst (fun _ x => nomatch x)⟩

theorem closed_subst {p : Polarity} (ty : Ty Empty p)
    (a : (p : Polarity) → Empty → Ty Empty p) : ty.subst a = ty := by
  apply Ty.rec (motive_1 := fun _ t => t.subst a = t)
    (motive_2 := fun _ t => t.subst a = t) (t := ty)
  all_goals intros <;> simp_all only [Ty.subst, RecordTy.subst]
  case param => rename_i x; exact nomatch x

/-- The value constructor is monomorphic in this frozen core; it yields a
curried arrow along its actual declaration payloads, not a parameterized enum. -/
theorem instance_iff (family : Nat) (args : List (AnnotationTy Empty)) (t : MonoTy) :
    (schemeOf family args).Instance t ↔ t = closedType family args := by
  constructor
  · rintro ⟨a,_,_,got⟩
    have exactType := Intro.subst_comp (fun _ (x : Empty) => nomatch x) a (closedType family args)
    change ((closedType family args).subst (fun _ x => nomatch x)).subst a = t at got
    rw [got,closed_subst] at exactType
    exact exactType
  · rintro rfl
    let a : (p : Polarity) → Fin 0 → Ty Empty p := fun _ i => i.elim0
    refine ⟨a,fun i => i.elim0,by intro b h; change b ∈ [] at h; simp at h,?_⟩
    change ((closedType family args).subst (fun _ x => nomatch x)).subst a = closedType family args
    rw [Intro.subst_comp, closed_subst]

/-- Numeric enum tags are fixed resolved declaration indices. A constructor
packet carries the authored monomorphic producer and allocates no new slot. -/
def code (env : Env) (family tag : Nat) : Option MonoTy := do
  let declaration ← env.enums[family]?
  let payload ← declaration.constructors[tag]?
  pure (closedType family payload)

theorem code_shape (env : Env) (family tag : Nat) (ty : MonoTy)
    (got : code env family tag = some ty) :
    ∃ declaration payload, env.enums[family]? = some declaration ∧
      declaration.constructors[tag]? = some payload ∧ ty = closedType family payload := by
  unfold code at got
  cases d : env.enums[family]? with
  | none => simp [d] at got
  | some decl =>
    cases r : decl.constructors[tag]? with
    | none => simp [d,r] at got
    | some payload =>
      simp [d,r] at got
      exact ⟨decl,payload,rfl,r,got.symm⟩

theorem code_typed (env : Env) (family tag : Nat) (ty : MonoTy)
    (found : code env family tag = some ty) (ctx : List Binding) :
    LocalTyping env.enums ctx (.ctor family tag) ty := by
  obtain ⟨d,r,seen,selected,rfl⟩ := code_shape env family tag ty found
  exact LocalTyping.ctor seen selected

def liftClosed {α : Type} {p : Polarity} (ty : Ty Empty p) : Ty α p :=
  ty.subst (fun _ x => Empty.elim x)

theorem subst_lift_closed {α : Type} {p : Polarity} (ty : Ty Empty p)
    (a : (q : Polarity) → α → Ty Empty q) :
    (liftClosed ty).subst a = ty := by
  rw [liftClosed,Intro.subst_comp,closed_subst]

def emit (env : Env) (family tag : Nat) : Option Scheme := do
  let declaration ← env.enums[family]?
  let payload ← declaration.constructors[tag]?
  pure (schemeOf family payload)

theorem emit_shape (env : Env) (family tag : Nat) (scheme : Scheme)
    (ok : emit env family tag = some scheme) :
    ∃ declaration payload, env.enums[family]? = some declaration ∧
      declaration.constructors[tag]? = some payload ∧ scheme = schemeOf family payload := by
  unfold emit at ok
  cases decl : env.enums[family]? with
  | none => simp [decl] at ok
  | some declaration =>
    cases read : declaration.constructors[tag]? with
    | none => simp [decl,read] at ok
    | some payload =>
      simp [decl,read] at ok
      exact ⟨declaration,payload,rfl,read,ok.symm⟩

theorem emit_sound (env : Env) (family tag : Nat) (scheme : Scheme)
    (ok : emit env family tag = some scheme) :
    (∃ t, scheme.Instance t) ∧ ∀ t, scheme.Instance t → Typing env (.ctor family tag) t := by
  obtain ⟨decl,args,found,read,rfl⟩ := emit_shape env family tag scheme ok
  refine ⟨⟨_,(instance_iff _ _ _).mpr rfl⟩,?_⟩
  intro t inst
  rw [(instance_iff _ _ _).mp inst]
  exact LocalTyping.ctor found read

private def CtorLower (env : Env) (expr : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer, out =>
    match expr with
    | .ctor family tag => ∀ decl args, env.enums[family]? = some decl →
        decl.constructors[tag]? = some args → Subtype (closedType family args) out
    | _ => True
  | .demand, _ => True

private theorem ctor_lower (env : Env) {ctx : List Binding} {e : Expr}
    {p : Polarity} {ty : Ty Empty p} (typed : LocalTyping env.enums ctx e ty) :
    CtorLower env e ty := by
  apply LocalTyping.rec (motive_1 := fun _ expr {_} t _ => CtorLower env expr t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case ctor =>
    intro ctx f t decl args found read decl' args' found' read'
    have eq := Option.some.inj (found.symm.trans found')
    subst decl'
    have eq := Option.some.inj (read.symm.trans read')
    subst args'
    exact Order.subtype_refl _
  case subsume =>
    intro ctx expr source target prior below ih
    cases expr <;> try exact True.intro
    intro decl args found read
    exact Order.subtype_trans (ih decl args found read) below

theorem emitted_principal (env : Env) (family tag : Nat) (scheme : Scheme)
    (actual : emit env family tag = some scheme)
    (out : MonoTy) (typed : Typing env (.ctor family tag) out) :
    ∃ inst, scheme.Instance inst ∧ Subtype inst out := by
  obtain ⟨decl,args,found,read,rfl⟩ := emit_shape env family tag scheme actual
  exact ⟨closedType family args,(instance_iff _ _ _).mpr rfl,
    ctor_lower env typed decl args found read⟩

private def ExistingCtor (env : Env) (expr : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer, _ =>
    match expr with
    | .ctor family tag => ∃ decl payload, env.enums[family]? = some decl ∧
        decl.constructors[tag]? = some payload
    | _ => True
  | .demand, _ => True

private theorem existing_of_typed (env : Env) {scope : List Binding} {expr : Expr}
    {p : Polarity} {ty : Ty Empty p} (h : LocalTyping env.enums scope expr ty) :
    ExistingCtor env expr ty := by
  apply LocalTyping.rec (motive_1 := fun _ e {_} t _ => ExistingCtor env e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case ctor => intro scope family tag decl args found read; exact ⟨decl,args,found,read⟩
  case subsume =>
    intro scope e a b _ _ existsBefore
    cases e <;> exact existsBefore

theorem emit_complete (env : Env) (family tag : Nat) (t : MonoTy)
    (typed : Typing env (.ctor family tag) t) :
    ∃ scheme, emit env family tag = some scheme := by
  obtain ⟨decl,payload, found, args⟩ := existing_of_typed env typed
  exact ⟨schemeOf family payload, by simp [emit,found,args]⟩

end Yulang.Goal.MonomorphicCtor
