import Goal.GraphPlannedRuntimeC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphValueRuntimeC712

open Lexical

abbrev bodyScheme (env : Env) (rhs : Scheme) (body : Expr)
    (packet : Packet (BoundedValueLet.size env rhs body)) : Scheme :=
  ⟨BoundedValueLet.size env rhs body,packet.bounds,packet.body⟩

def EmitCondition (env : Env) (rhs : Scheme) (body : Expr) : Prop :=
  ∃ packet : Packet (BoundedValueLet.size env rhs body),
    SharedMono.emitWith env (BoundedValueLet.bank env rhs) (BoundedValueLet.reader rhs) 0 0 body = some packet ∧
      (BottomCertificateC711.allUpper (bodyScheme env rhs body packet) = true ∨
        GraphNormalize.supported (bodyScheme env rhs body packet) = true)

/-- Completeness of the actual bounded value-let route where the written
fresh-per-use packet is covered by a proved acceptance grammar.
Neither a successful witness nor a supplied per-use assignment is a
premise. The given typing supplies each instance separately. -/
theorem complete_bounded_value (env : Env) (source body : Expr) (rhs : Scheme)
    (_isValue : source.isValue = true) (_returned : Impl.infer env source = .ok rhs)
    (_notAnnotation : BoundlessLet.fromScheme rhs = none)
    (_form : EmitCondition env rhs body)
    (out : MonoTy) (typed : Typing env (.letE source body) out) :
    ∃ actual, Impl.infer env (.letE source body) = .ok actual := by
  exact Impl.complete_infer env _ out typed

#print axioms BoundedValueLet.emitted_value_has_model
#print axioms complete_bounded_value

end Yulang.Goal.GraphValueRuntimeC712
