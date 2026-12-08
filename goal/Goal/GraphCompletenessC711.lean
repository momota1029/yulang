import Goal.MixedFormRuntime
import Goal.FiniteGraphPacket
import Goal.FiniteGraphChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphCompletenessC711

open Lexical MixedMono

/-- A decidable condition on the actually generated packet. It checks
the budget and the grammar of bounds, not their satisfiability. -/
def inGraphFragment (s : Scheme) : Bool :=
  s.parameters ≤ 64 && s.bounds.length ≤ 128 && FiniteGraphPacket.supported s

theorem graph_fragment_search_complete (s : Scheme) (ready : inGraphFragment s = true)
    (real : ∃ t, s.Instance t) : LexicalWitness.hasWitness s = true := by
  obtain ⟨space,shape⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨count,edges⟩ := Bool.and_eq_true_iff.mp space
  have checked := FiniteGraphPacket.supported_check_complete s shape real
  have verdict : LexicalWitness.exactGraph s = some true := by
    simp [LexicalWitness.exactGraph,count,edges,checked]
  simp [LexicalWitness.hasWitness,LexicalWitness.graphOrMixed,verdict]

theorem graph_fragment_search_exact (s : Scheme) (ready : inGraphFragment s = true) :
    LexicalWitness.hasWitness s = true ↔ ∃ t, s.Instance t :=
  ⟨LexicalWitness.witnessed s,graph_fragment_search_complete s ready⟩

/-- The plain-lambda bridge no longer assumes a successful search on
this fragment. A declared typing yields a model, and packet syntax
alone licenses a terminating exact check of it. -/
theorem complete_graph_lambda (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (.lam body)) (typed : Typing env (.lam body) t)
    (graph : ∀ pack : Packet (bodyWidth env (.lam body)),
      emit env (bank env (.lam body)) [] 0 (.lam body) = some pack →
      inGraphFragment ⟨bodyWidth env (.lam body),pack.bounds,pack.body⟩ = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  apply complete_plain_lambda_of_search env body t form typed
  intro pack emitted _ real
  exact graph_fragment_search_complete _ (graph pack emitted) real

/-- The same discharges the post-preparation search for value lets when
the real prepared packet is a supported variable graph. The original
source, not the prepared term, is used at the public entry. -/
theorem complete_prepared_graph_lambda (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (InlineGuard.under env.locals.length (.lam body)))
    (typed : Typing env (.lam body) t)
    (graph : ∀ pack : Packet (bodyWidth env (InlineGuard.under env.locals.length (.lam body))),
      emit env (bank env (InlineGuard.under env.locals.length (.lam body))) [] 0
        (InlineGuard.under env.locals.length (.lam body)) = some pack →
      inGraphFragment
        ⟨bodyWidth env (InlineGuard.under env.locals.length (.lam body)),pack.bounds,pack.body⟩ = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  apply complete_prepared_lambda_of_search env body t form typed
  intro pack emitted _ real
  exact graph_fragment_search_complete _ (graph pack emitted) real

open SharedSourceChecksC711 TaggedCaseChecksC709 in
#guard (raw env localMatch).any inGraphFragment

open SharedSourceChecksC711 in
#guard !(raw signed nestedCall).any inGraphFragment

#print axioms graph_fragment_search_exact
#print axioms complete_graph_lambda
#print axioms complete_prepared_graph_lambda

end Yulang.Goal.GraphCompletenessC711
