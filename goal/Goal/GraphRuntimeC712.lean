import Goal.GraphCompletenessC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphRuntimeC712

open Lexical MixedMono

theorem normalized_search_complete (s : Scheme) (ready : GraphNormalize.supported s = true)
    (model : ∃ t, s.Instance t) : LexicalWitness.hasWitness s = true := by
  have joined := GraphNormalize.positive_complete s ready model
  cases early : LexicalWitness.exactGraph s with
  | none => exact LexicalWitness.decided_normalized _ true early joined
  | some v =>
    cases v
    · exact False.elim (LexicalWitness.exact_graph_negative s early model)
    · exact LexicalWitness.decided_original _ true early

theorem normalized_search_exact (s : Scheme) (ready : GraphNormalize.supported s = true) :
    LexicalWitness.hasWitness s = true ↔ ∃ t, s.Instance t :=
  ⟨LexicalWitness.witnessed s,normalized_search_complete s ready⟩


/-- A decision about the packet emitted from this very lambda can be
lifted to the real inference entry. The public entry may keep a prior
sound inference, so the theorem does not preselect its returned scheme. -/
theorem accepted_raw_reaches_infer (env : Env) (body : Expr)
    (accepted : (SharedSourceChecksC711.raw env (.lam body)).bind GraphNormalize.decision = some true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  cases emitted : emit (n := bodyWidth env (.lam body)) env (bank env (.lam body)) [] 0 (.lam body) with
  | none => simp [SharedSourceChecksC711.raw,emitted] at accepted
  | some pack =>
    let scheme : Scheme := ⟨bodyWidth env (.lam body),pack.bounds,pack.body⟩
    by_cases closed : pack.needs = []
    · have passed : GraphNormalize.decision scheme = some true := by
        simpa [SharedSourceChecksC711.raw,emitted,closed,scheme] using accepted
      have shape : GraphNormalize.supported scheme = true := by simp [GraphNormalize.supported,passed]
      have search := normalized_search_complete scheme shape (GraphNormalize.yes_has_model _ passed)
      have mixed : runLexical env (.lam body) = some scheme := by
        unfold runLexical
        rw [emitted]
        change (if pack.needs.isEmpty && LexicalWitness.hasWitness scheme then some scheme else none) = some scheme
        simp [closed,search]
      obtain ⟨out,kept⟩ := AliasRoutes.lexical_succeeds_of_mixed_lambda env body scheme mixed
      cases fast : Impl.inferFast env (.lam body) with
      | ok prior => exact ⟨prior,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
      | error why => exact ⟨out,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast,kept])⟩
    · simp [SharedSourceChecksC711.raw,emitted,closed] at accepted

theorem accepted_working_raw_reaches_infer (env : Env) (body : Expr) (residual : Scheme)
    (seen : (SharedSourceChecksC711.raw env (.lam body)).bind GraphNormalize.working = some residual)
    (passed : GraphNormalize.residualDecision residual = some true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  apply accepted_raw_reaches_infer
  cases h : SharedSourceChecksC711.raw env (.lam body) with
  | none => simp [h] at seen
  | some packet =>
    have normalized : GraphNormalize.working packet = some residual := by simpa [h] using seen
    simpa only [h,Option.bind_some] using
      GraphNormalize.decision_from_working packet residual true normalized passed

/-- Completeness for the real output-graph grammar on a lambda.
Membership asks only what was written after normalization, not
whether some proposed witness happened to work. -/
theorem complete_output_graph_lambda (env : Env) (body : Expr) (type : MonoTy)
    (plain : Plain env [] (.lam body)) (typed : Typing env (.lam body) type)
    (belongs : ∀ residual, (SharedSourceChecksC711.raw env (.lam body)).bind GraphNormalize.working = some residual →
      GraphNormalize.exactOutputGrammar residual = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  obtain ⟨pack,t,emitted,closed,fits,_⟩ := typed_plain_has_ground_model env (.lam body) type plain typed
  let scheme : Scheme := ⟨bodyWidth env (.lam body),pack.bounds,pack.body⟩
  have written : SharedSourceChecksC711.raw env (.lam body) = some scheme := by
    simp [SharedSourceChecksC711.raw,emitted,closed,scheme]
  have models := (GraphNormalize.working_exact scheme).mpr ⟨t,fits⟩
  cases prepared : GraphNormalize.working scheme with
  | none => rw [prepared] at models; exact False.elim models
  | some residual =>
    have seen : (SharedSourceChecksC711.raw env (.lam body)).bind GraphNormalize.working = some residual := by
      simp only [written,Option.bind_some,prepared]
    rw [prepared] at models
    exact accepted_working_raw_reaches_infer env body residual seen
      (GraphNormalize.exact_output_residual_complete residual (belongs residual seen) models)

#print axioms complete_output_graph_lambda

theorem rejected_raw_has_no_typing (env : Env) (source : Expr)
    (form : Plain env [] source)
    (rejected : (SharedSourceChecksC711.raw env source).bind GraphNormalize.decision = some false) :
    ¬ ∃ t, Typing env source t := by
  rintro ⟨t,typed⟩
  obtain ⟨pack,u,built,closed,model,_⟩ := typed_plain_has_ground_model env source t form typed
  let scheme : Scheme := ⟨bodyWidth env source,pack.bounds,pack.body⟩
  have no : GraphNormalize.decision scheme = some false := by
    simpa [SharedSourceChecksC711.raw,built,closed,scheme] using rejected
  exact GraphNormalize.no_has_no_model _ no ⟨u,model⟩

#print axioms accepted_raw_reaches_infer
#print axioms rejected_raw_has_no_typing

/-- An exact negative on the original generated packet rules out
typing of the source, not just this candidate. The independent Plain
judgment supplies the only coverage premise. In particular, rewriting
the input or retrying a second inference route cannot rescue it. -/
theorem untypable_if_exact_negative (env : Env) (source : Expr)
    (form : Plain env [] source) (pack : Packet (bodyWidth env source))
    (built : emit env (bank env source) [] 0 source = some pack)
    (no : GraphNormalize.decision ⟨bodyWidth env source,pack.bounds,pack.body⟩ = some false) :
    ¬ ∃ t, Typing env source t := by
  rintro ⟨t,typed⟩
  obtain ⟨actual,u,emission,_,model,_⟩ := typed_plain_has_ground_model env source t form typed
  have same : actual = pack := Option.some.inj (emission.symm.trans built)
  subst actual
  exact GraphNormalize.no_has_no_model _ no ⟨u,model⟩

theorem public_rejects_if_exact_negative (env : Env) (source : Expr)
    (form : Plain env [] source) (pack : Packet (bodyWidth env source))
    (built : emit env (bank env source) [] 0 source = some pack)
    (no : GraphNormalize.decision ⟨bodyWidth env source,pack.bounds,pack.body⟩ = some false) :
    Impl.infer env source = .error .untypable := by
  cases result : Impl.infer env source with
  | error why => cases why; rfl
  | ok returned =>
    have ⟨inhabited,all⟩ := Impl.implemented_returns_are_sound env source returned result
    obtain ⟨type,inst⟩ := inhabited
    exact False.elim (untypable_if_exact_negative env source form pack built no ⟨type,all type inst⟩)

/-- Grammar of the normalized actual packet replaces a search-success
premise. The chosen witness is never added to the source inputs. -/
theorem complete_normalized_lambda (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (.lam body)) (typed : Typing env (.lam body) t)
    (graph : ∀ pack : Packet (bodyWidth env (.lam body)),
      emit env (bank env (.lam body)) [] 0 (.lam body) = some pack →
      GraphNormalize.supported ⟨bodyWidth env (.lam body),pack.bounds,pack.body⟩ = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  apply complete_plain_lambda_of_search env body t form typed
  intro pack emitted _ real
  exact normalized_search_complete _ (graph pack emitted) real

theorem complete_normalized_prepared_lambda (env : Env) (body : Expr) (t : MonoTy)
    (form : Plain env [] (InlineGuard.under env.locals.length (.lam body)))
    (typed : Typing env (.lam body) t)
    (graph : ∀ pack : Packet (bodyWidth env (InlineGuard.under env.locals.length (.lam body))),
      emit env (bank env (InlineGuard.under env.locals.length (.lam body))) [] 0
        (InlineGuard.under env.locals.length (.lam body)) = some pack →
      GraphNormalize.supported
        ⟨bodyWidth env (InlineGuard.under env.locals.length (.lam body)),pack.bounds,pack.body⟩ = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  apply complete_prepared_lambda_of_search env body t form typed
  intro pack emitted _ real
  exact normalized_search_complete _ (graph pack emitted) real

abbrev env := TaggedCaseChecksC709.env
abbrev bothTags := TaggedCaseChecksC709.bothTags
abbrev dataType := TaggedCaseChecksC709.dataType
abbrev resTy := TaggedCaseChecksC709.desiredOutput
def inner (other : Expr) : Expr :=
  .caseE (.lit .unit) [(.wildcard,.var 0),(.wildcard,other)]
def term (other : Expr) : Expr := .lam (.caseE (inner other) bothTags)

private theorem shared_inner_typed :
    LocalTyping env.enums [.parameter (.nominal 0)] (inner (.var 0)) (.nominal 0 : MonoTy) := by
  have member : BindingTyping env.enums (.parameter (.nominal 0)) (Ty.nominal 0 : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (Ty.nominal 0 : MonoTy))
  have read : LocalTyping env.enums [.parameter (.nominal 0)] (.var 0) (.nominal 0 : MonoTy) :=
    LocalTyping.var rfl member
  exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
    (.inl ⟨(.wildcard,.var 0),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := []) rfl read (ArmsTyping.cons (locals := []) rfl read ArmsTyping.nil))

theorem nested_tagged_term_typed :
    Typing env (term (.var 0)) (.arrow (.nominal 0) resTy) := by
  apply LocalTyping.lam
  apply ClosedCase.localTypingOfArms env _ (inner (.var 0)) 0 bothTags resTy rfl shared_inner_typed
  refine ArmsTyping.cons (locals := [.unit]) ⟨rfl,dataType,[.unit],rfl,rfl,rfl,rfl⟩ ?_ ?_
  · exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).1)
  · refine ArmsTyping.cons (locals := [.bool]) ⟨rfl,dataType,[.bool],rfl,rfl,rfl,rfl⟩ ?_ ArmsTyping.nil
    exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).2)

def actual (other : Expr) : Option Scheme := SharedSourceChecksC711.raw env (term other)
def publicSuccess (other : Expr) : Bool :=
  match Impl.infer env (term other) with | .ok _ => true | .error _ => false

#guard (actual (.var 0)).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some true)
#guard publicSuccess (.var 0)

-- A closed record in the second written branch cannot inhabit a nominal
-- scrutinee. It stays a checked contradiction, even after splitting.
#guard (actual (.record [])).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some false)
#guard !publicSuccess (.record [])

#print axioms normalized_search_exact
#print axioms untypable_if_exact_negative
#print axioms public_rejects_if_exact_negative
#print axioms complete_normalized_lambda
#print axioms complete_normalized_prepared_lambda
#print axioms nested_tagged_term_typed

end Yulang.Goal.GraphRuntimeC712
