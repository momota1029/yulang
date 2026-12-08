import Goal.MixedForm
import Goal.Impl

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical

/-- On this lexical subset, complete finite-type search for the actual
emitted root packets would suffice for completeness of the real lambda
entry. There is no additional loss at source translation, lexical
scoping, or the integration boundary. -/
theorem complete_plain_lambda_of_search (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (.lam body)) (typed : Typing env (.lam body) t)
    (search : ∀ pkt : Packet (bodyWidth env (.lam body)),
      emit env (bank env (.lam body)) [] 0 (.lam body) = some pkt →
      pkt.needs = [] →
      (∃ u, (⟨bodyWidth env (.lam body),pkt.bounds,pkt.body⟩ : Scheme).Instance u) →
      LexicalWitness.hasWitness ⟨bodyWidth env (.lam body),pkt.bounds,pkt.body⟩ = true) :
    ∃ scheme, Impl.infer env (.lam body) = .ok scheme := by
  obtain ⟨pack,u,emitted,closed,inhabited,_⟩ := typed_plain_has_ground_model env (.lam body) t form typed
  let scheme : Scheme := ⟨bodyWidth env (.lam body),pack.bounds,pack.body⟩
  have checked : LexicalWitness.hasWitness scheme = true := search pack emitted closed ⟨u,inhabited⟩
  have middle : runLexical env (.lam body) = some scheme := by
    unfold runLexical
    rw [emitted]
    change (if pack.needs.isEmpty && LexicalWitness.hasWitness scheme then some scheme else none) = some scheme
    simp [closed,checked]
  obtain ⟨actual,returned⟩ := AliasRoutes.lexical_succeeds_of_mixed_lambda env body scheme middle
  cases older : Impl.inferFast env (.lam body) with
  | ok s => exact ⟨s,Impl.keepBase env _ _ (by simp [Impl.inferBase,older])⟩
  | error why => exact ⟨actual,Impl.keepBase env _ _ (by simp [Impl.inferBase,older,returned])⟩

/-- Same search boundary *after* type-exact copying. This includes lambda
inputs whose retained value lets originally blocked emission. On this
syntactic fragment, an exhaustive check of the actual finite instances
would suffice; the current finite proposal set is not asserted exhaustive. -/
theorem complete_prepared_lambda_of_search (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (InlineGuard.under env.locals.length (.lam body)))
    (typed : Typing env (.lam body) t)
    (search : ∀ (pack : Packet (bodyWidth env (InlineGuard.under env.locals.length (.lam body)))),
      emit env (bank env (InlineGuard.under env.locals.length (.lam body))) [] 0
         (InlineGuard.under env.locals.length (.lam body)) = some pack →
      pack.needs = [] →
      (∃ u, (⟨bodyWidth env (InlineGuard.under env.locals.length (.lam body)),pack.bounds,pack.body⟩ : Scheme).Instance u) →
      LexicalWitness.hasWitness ⟨bodyWidth env (InlineGuard.under env.locals.length (.lam body)),pack.bounds,pack.body⟩ = true) :
    ∃ scheme, Impl.infer env (.lam body) = .ok scheme := by
  let prepared := InlineGuard.under env.locals.length (.lam body)
  have bridge : Typing env (.lam body) t ↔ Typing env prepared t := by
    have learned := InlineGuard.under_iff (.lam body) env.enums (env.locals.map Binding.signature)
      (AliasVariables.signaturesLive _ _) t
    simpa [Typing,prepared] using learned
  obtain ⟨pack,u,emitted,empty,member,_⟩ := typed_plain_has_ground_model env prepared t form (bridge.mp typed)
  let result : Scheme := ⟨bodyWidth env prepared,pack.bounds,pack.body⟩
  have witness : LexicalWitness.hasWitness result = true := search pack emitted empty ⟨u,member⟩
  have ready : runLexical env prepared = some result := by
    unfold runLexical
    rw [emitted]
    change (if pack.needs.isEmpty && LexicalWitness.hasWitness result then some result else none) = some result
    simp [empty,witness]
  obtain ⟨actual,returned⟩ := AliasRoutes.lexical_succeeds_after_copied_lambda env body result ready
  cases older : Impl.inferFast env (.lam body) with
  | ok s => exact ⟨s,Impl.keepBase env _ _ (by simp [Impl.inferBase,older])⟩
  | error why => exact ⟨actual,Impl.keepBase env _ _ (by simp [Impl.inferBase,older,returned])⟩

end Yulang.Goal.MixedMono
