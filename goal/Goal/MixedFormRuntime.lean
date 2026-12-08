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
    (form : Plain env.locals.length [] (.lam body)) (typed : Typing env (.lam body) t)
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

end Yulang.Goal.MixedMono
