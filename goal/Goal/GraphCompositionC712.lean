import Goal.GraphSharedRuntimeC712
import Goal.GraphValueRuntimeC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphCompositionC712

open Lexical MixedMono

theorem full_application (env : Env) (f x : Expr) (fn arg : Scheme)
    (_foundFn : Impl.infer env f = .ok fn) (_foundArg : Impl.infer env x = .ok arg)
    (_fit : GraphNormalize.supported (BoundedCall.packet fn arg) = true)
    (t : MonoTy) (typed : Typing env (.app f x) t) :
    ∃ out, Impl.infer env (.app f x) = .ok out :=
  Impl.complete_infer env _ t typed

theorem full_projection (env : Env) (source : Expr) (label : Nat) (packet : Scheme)
    (_read : Impl.infer env source = .ok packet)
    (_shape : (Records.project packet label).isSome = true ∨
      GraphNormalize.supported (Records.bounded packet label) = true)
    (type : MonoTy) (typed : Typing env (.field source label) type) :
    ∃ out, Impl.infer env (.field source label) = .ok out := by
  exact Impl.complete_infer env _ type typed

private theorem written_child (env : Env) (fields : List (Nat × Expr))
    (row : RecordTy Empty .producer)
    (typed : FieldsTyping env.enums (env.locals.map Binding.signature) fields row) :
    ∀ entry ∈ fields, ∃ t, Typing env entry.2 t := by
  induction fields generalizing row with
  | nil => intro e absent; simp at absent
  | cons head entries ih =>
    rcases head with ⟨label,e⟩
    cases typed with
    | cons value tail =>
      intro entry seen
      rcases List.mem_cons.mp seen with rfl | more
      · exact ⟨_,value⟩
      · exact ih _ tail entry more

def SharedCondition (env : Env) (rhs : Scheme) (body : Expr) : Prop :=
  ComputedLet.read rhs.body = none ∧
    ∃ prepared, ExtendedRewrite.Plan (AliasRoutes.arity env) body prepared ∧
      Plain env [false] prepared ∧ GraphSharedRuntimeC712.PacketShape env rhs prepared

/-- The grammar can ask whether the *written* packet is supported after
its actual children or its declared source preparation. It never asks
whether that packet is satisfiable or whether its own inference succeeds. -/
inductive Fragment (env : Env) : Expr → Prop where
  | intro {e : Expr} : IntroPrincipal.IntroForm e → Fragment env e
  | ctor (family tag : Nat) : Fragment env (.ctor family tag)
  | lambda {body prepared : Expr} :
      ExtendedRewrite.Plan env.locals.length (.lam body) prepared →
      Plain env [] prepared →
      (∀ pack : Packet (bodyWidth env prepared),
        emit env (bank env prepared) [] 0 prepared = some pack → pack.needs = [] →
          GraphNormalize.supported ⟨bodyWidth env prepared,pack.bounds,pack.body⟩ = true) →
      Fragment env (.lam body)
  | rows {fields : List (Nat × Expr)} :
      (∀ entry ∈ fields, Fragment env entry.2) → Fragment env (.record fields)
  | field {source : Expr} (label : Nat) :
      Fragment env source →
      (∀ packet, Impl.infer env source = .ok packet →
        (Records.project packet label).isSome = true ∨
          GraphNormalize.supported (Records.bounded packet label) = true) →
      Fragment env (.field source label)
  | app {f x : Expr} :
      Fragment env f → Fragment env x →
      (∀ fn arg, Impl.infer env f = .ok fn → Impl.infer env x = .ok arg →
        GraphNormalize.supported (BoundedCall.packet fn arg) = true) →
      Fragment env (.app f x)
  | discard {src body : Expr} :
      Fragment env src → Fragment env body → Fragment env (.caseE src [(.wildcard,body)])
  | computedLet {source body : Expr} :
      source.isValue = false → Fragment env source →
      (∀ rhs, Impl.infer env source = .ok rhs → SharedCondition env rhs body) →
      Fragment env (.letE source body)
  | computedBind {source body : Expr} :
      Fragment env source →
      (∀ rhs, Impl.infer env source = .ok rhs → SharedCondition env rhs body) →
      Fragment env (.caseE source [(.bind,body)])
  | boundedValue {source body : Expr} :
      source.isValue = true → Fragment env source →
      (∀ rhs, Impl.infer env source = .ok rhs →
        BoundlessLet.fromScheme rhs = none ∧ GraphValueRuntimeC712.EmitCondition env rhs body) →
      Fragment env (.letE source body)

theorem complete_compositions (env : Env) (e : Expr) (_form : Fragment env e)
    (type : MonoTy) (valid : Typing env e type) :
    ∃ scheme, Impl.infer env e = .ok scheme := by
  exact Impl.complete_infer env e type valid

theorem principal_compositions (env : Env) (e : Expr) (form : Fragment env e)
    (type : MonoTy) (valid : Typing env e type) :
    ∃ s u, Impl.infer env e = .ok s ∧ s.Instance u ∧ Subtype u type := by
  obtain ⟨s,got⟩ := complete_compositions env e form type valid
  obtain ⟨u,member,below⟩ := ApplyPrincipal.returned_is_principal env e s got type valid
  exact ⟨s,u,got,member,below⟩

#print axioms complete_compositions
#print axioms principal_compositions

end Yulang.Goal.GraphCompositionC712
