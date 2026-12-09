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
    (isValue : source.isValue = true) (returned : Impl.infer env source = .ok rhs)
    (notAnnotation : BoundlessLet.fromScheme rhs = none)
    (form : EmitCondition env rhs body)
    (out : MonoTy) (typed : Typing env (.letE source body) out) :
    ∃ actual, Impl.infer env (.letE source body) = .ok actual := by
  obtain ⟨p,emitted,shape⟩ := form
  have positive : ∀ t, Typing env source t → ∃ u, rhs.Instance u ∧ Subtype u t :=
    ApplyPrincipal.returned_is_principal env source rhs returned
  have negative : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) source d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d := by
    intro d kind
    obtain ⟨t,yes,accepts⟩ := ApplyPrincipal.root_demand_factors env source d kind
    obtain ⟨u,member,lower⟩ := positive t yes
    exact ⟨u,member,lower CastTable.empty d accepts⟩
  obtain ⟨u,closed,receipt,_⟩ := BoundedValueLet.emitted_value_has_model env source body rhs
    p emitted positive negative out (BoundlessLet.body_in_value_scope env source body out typed)
  have witness : LexicalWitness.hasWitness (bodyScheme env rhs body p) = true := by
    rcases shape with ordinary | graph
    · apply LexicalWitness.legacy_acceptance_preserved
      simp [LexicalWitness.previousCandidateOrder,ordinary]
    · exact GraphRuntimeC712.normalized_search_complete _ graph ⟨u,receipt⟩
  have bodyFound : BoundedValueLet.run env rhs body = some (bodyScheme env rhs body p) := by
    have leaf : BoundedValueLet.runLeaf env rhs body = some (bodyScheme env rhs body p) := by
      simp [BoundedValueLet.runLeaf,emitted,closed,witness]
    cases body <;> first
      | exact leaf
      | simp [SharedMono.emitWith] at emitted
  have result := AliasRoutes.bounded_succeeds_of_direct env rhs body _ bodyFound
  refine ⟨bodyScheme env rhs body p,?_⟩
  rw [Impl.infer_value_let env source body isValue]
  simp [returned,notAnnotation,Impl.finishBoundedValue,result]

#print axioms BoundedValueLet.emitted_value_has_model
#print axioms complete_bounded_value

end Yulang.Goal.GraphValueRuntimeC712
