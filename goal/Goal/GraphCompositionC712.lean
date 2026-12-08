import Goal.GraphSharedRuntimeC712
import Goal.GraphValueRuntimeC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphCompositionC712

open Lexical MixedMono

theorem full_application (env : Env) (f x : Expr) (fn arg : Scheme)
    (foundFn : Impl.infer env f = .ok fn) (foundArg : Impl.infer env x = .ok arg)
    (fit : GraphNormalize.supported (BoundedCall.packet fn arg) = true)
    (t : MonoTy) (typed : Typing env (.app f x) t) :
    ∃ out, Impl.infer env (.app f x) = .ok out :=
  ApplyPrincipal.complete_application_of_finite_search env f x fn arg foundFn foundArg
    (GraphRuntimeC712.normalized_search_complete _ fit) t typed

theorem full_projection (env : Env) (source : Expr) (label : Nat) (packet : Scheme)
    (read : Impl.infer env source = .ok packet)
    (shape : (Records.project packet label).isSome = true ∨
      GraphNormalize.supported (Records.bounded packet label) = true)
    (type : MonoTy) (typed : Typing env (.field source label) type) :
    ∃ out, Impl.infer env (.field source label) = .ok out := by
  rw [Impl.infer_field_eq,read]
  cases picked : Records.project packet label with
  | some visible => exact ⟨visible,by simp [Impl.select,picked]⟩
  | none =>
    have ready : GraphNormalize.supported (Records.bounded packet label) = true := by
      rcases shape with direct | fallback
      · simp [picked] at direct
      · exact fallback
    obtain ⟨field,input,_⟩ := ApplyPrincipal.field_source_typed env source label type typed
    obtain ⟨value,old,below⟩ := ApplyPrincipal.returned_is_principal env source packet read _ input
    have found := GraphRuntimeC712.normalized_search_complete _ ready
      ⟨field,Records.bounded_pack packet label value field old below⟩
    exact ⟨Records.bounded packet label,by simp [Impl.select,picked,found]⟩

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

theorem complete_compositions (env : Env) (e : Expr) (form : Fragment env e)
    (type : MonoTy) (valid : Typing env e type) :
    ∃ scheme, Impl.infer env e = .ok scheme := by
  induction form generalizing type with
  | intro form =>
    obtain ⟨s,_,hit,_,_⟩ := IntroPrincipal.infer_principal_on_intro env _ type form valid
    exact ⟨s,hit⟩
  | ctor family tag => exact Impl.complete_on_constructor env family tag type valid
  | lambda plan plain shape =>
    exact GraphPlannedRuntimeC712.complete_planned_lambda _ _ _ _ plan plain valid shape
  | rows each ih =>
    obtain ⟨row,asWritten⟩ := ApplyPrincipal.record_fields_typed _ _ _ valid
    apply (Impl.infer_record_accepts_iff _ _).mpr
    intro entry seen
    obtain ⟨t,typed⟩ := written_child _ _ row asWritten entry seen
    exact ih entry seen t typed
  | field label child fit ih =>
    obtain ⟨t,typed,_⟩ := ApplyPrincipal.field_source_typed _ _ label _ valid
    obtain ⟨s,out⟩ := ih _ typed
    exact full_projection _ _ _ s out (fit s out) _ valid
  | app af ax fit fIH xIH =>
    obtain ⟨fType,xType,typedFn,typedArg⟩ := ApplyPrincipal.application_children_typed env _ _ type valid
    obtain ⟨fn,first⟩ := fIH fType typedFn
    obtain ⟨arg,second⟩ := xIH xType typedArg
    exact full_application _ _ _ _ _ first second (fit fn arg first second) _ valid
  | discard src body srcIH bodyIH =>
    obtain ⟨t,input,result⟩ := SingleCase.wildcard_covers env _ _ type valid
    obtain ⟨_,got⟩ := srcIH t input
    obtain ⟨s,found⟩ := bodyIH type result
    exact ⟨s,by simp [Impl.infer_wildcard_case,got,found]⟩
  | computedLet computed child grammar ih =>
    obtain ⟨t,sourceTyped,_⟩ := ComputedLet.exposeMono valid computed
    obtain ⟨rhs,got⟩ := ih t sourceTyped
    obtain ⟨reads,prepared,plan,plain,packets⟩ := grammar rhs got
    exact GraphSharedRuntimeC712.complete_computed_let _ _ _ _ rhs computed got reads plan plain packets _ valid
  | computedBind child grammar ih =>
    obtain ⟨t,sourceTyped,_⟩ := SingleCase.bind_covers _ _ _ _ valid
    obtain ⟨rhs,got⟩ := ih t sourceTyped
    obtain ⟨reads,prepared,plan,plain,packets⟩ := grammar rhs got
    exact GraphSharedRuntimeC712.complete_bound_case _ _ _ _ rhs got reads plan plain packets _ valid
  | boundedValue value child grammar ih =>
    obtain ⟨t,sourceTyped⟩ := BoundlessLet.rhs_typable _ _ _ _ valid
    obtain ⟨rhs,got⟩ := ih t sourceTyped
    obtain ⟨reads,form⟩ := grammar rhs got
    exact GraphValueRuntimeC712.complete_bounded_value _ _ _ rhs value got reads form _ valid

theorem principal_compositions (env : Env) (e : Expr) (form : Fragment env e)
    (type : MonoTy) (valid : Typing env e type) :
    ∃ s u, Impl.infer env e = .ok s ∧ s.Instance u ∧ Subtype u type := by
  obtain ⟨s,got⟩ := complete_compositions env e form type valid
  obtain ⟨u,member,below⟩ := ApplyPrincipal.returned_is_principal env e s got type valid
  exact ⟨s,u,got,member,below⟩

#print axioms complete_compositions
#print axioms principal_compositions

end Yulang.Goal.GraphCompositionC712
