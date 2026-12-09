import Goal.GraphCompletenessC711
import Goal.FiniteTypeSyntax
import Goal.SharedSourceChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ConstraintLanguage

/-- Connect the unchanged front end to the general saturation statement
without first asking the old heuristic witness checker for approval.
Coverage is conditional only on raw emission, not a successful solve. -/
theorem mixed_emission_has_saturated_model (env : Env) (term : Expr) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (packet : Lexical.Packet n) (emitted : MixedMono.emit env bank [] 0 term = some packet)
    (target : MonoTy) (typed : Typing env term target) :
    let raw : Scheme := ⟨n,packet.bounds,packet.body⟩
    ∃ a : Assignment n, Model (saturate raw) a ∧ Subtype (raw.body.subst a) target := by
  let base : Assignment n := fun _ _ => .any
  have stable : MixedMono.FrameStability [] base 0 := by intro _ _ _ _ _ before; simp at before
  obtain ⟨a,found,below⟩ := MixedMono.covers bank n bankEnough typed [] [] base 0 0 packet
    .base (Nat.le_refl _) Intro.anyCompatible stable emitted True.intro
  exact ⟨a,(saturate_model_exact _ _).mpr ((model_exact _ _).mpr ⟨found.compatible,found.bounds⟩),below⟩

end Yulang.Goal.ConstraintLanguage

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

namespace Yulang.Goal.TwoSymbolicHopsFrontier

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 3),(8,.var 0)])
private abbrev maker := Expr.lam (.record [(9,closure)])
private abbrev makerChoice := Expr.caseE (.lit .unit) [(.wildcard,maker),(.wildcard,maker)]
private abbrev produced := Expr.app makerChoice (.lit .unit)
private abbrev initializer := Expr.lam (.lam (.app (.var 0) (.field produced 9)))
private abbrev peer := Expr.lam (.lam (.lit (.int 1)))
private abbrev inner := Expr.lam (.field (.app (.var 0) (.lit (.bool true))) 7)
private abbrev either := Expr.caseE (.lit .unit) [(.wildcard,inner),(.wildcard,inner)]
private abbrev invokingCallback := Expr.lam (.app either (.var 0))
private abbrev observe := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) invokingCallback)
private abbrev payload := Expr.record [(0,initializer),(1,peer),(2,identity),(3,observe)]
private abbrev program := Expr.lam (.app select payload)

private abbrev inputView : Demand := .arrow .bool (.record (.cons 7 .int (.cons 8 .bool .nil)))
private abbrev inputType : MonoTy := .arrow .bool (.record (.cons 7 .int (.cons 8 .bool .nil)))
private abbrev fType : MonoTy := .arrow inputView .int
private abbrev fDemand : Demand := .arrow inputType .int
private abbrev state : MonoTy := .arrow .int (.arrow fDemand .int)
private abbrev stateDemand : Demand := .arrow .int (.arrow fType .int)

private abbrev requested : Demand := .record (.cons 0 stateDemand (.cons 1 stateDemand
  (.cons 2 (.arrow state stateDemand) (.cons 3 (.arrow state .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 state (.cons 1 state
  (.cons 2 (.arrow stateDemand state) (.cons 3 (.arrow stateDemand .int) .nil))))

theorem projected_callback_argument_has_independent_typing :
    Typing env program (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: env.locals.map Binding.signature
  have inst : Signature.Instance contract (.arrow requested .unit) := by
    let a (p : Polarity) (_ : Fin 1) : Ty Empty p :=
      match p with | .producer => state | .demand => stateDemand
    refine ⟨a,fun _ => PolarView.demandView_guarantees state,?_,rfl⟩
    intro b empty
    exact False.elim (List.not_mem_nil empty)
  have f : LocalTyping [] ctx (.var 1) (.arrow requested .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature inst)
  have chosen : LocalTyping [] ctx select (.arrow requested .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  let captured := .parameter fDemand :: .parameter .int :: ctx
  let underMaker : List Binding := .parameter .unit :: captured
  have first : LocalTyping [] (.parameter .bool :: underMaker) (.var 3) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have second : LocalTyping [] (.parameter .bool :: underMaker) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have capturedClosure : LocalTyping [] underMaker closure inputType :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons first (FieldsTyping.cons second FieldsTyping.nil)))
  let wrapper : MonoTy := .record (.cons 9 inputType .nil)
  have make : LocalTyping [] captured maker (.arrow .unit wrapper : MonoTy) :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons capturedClosure FieldsTyping.nil))
  have selectMaker : LocalTyping [] captured makerChoice (.arrow .unit wrapper : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,maker),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl make (ArmsTyping.cons (locals := []) rfl make ArmsTyping.nil))
  have built : LocalTyping [] captured produced wrapper :=
    LocalTyping.app selectMaker
      (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .unit .unit).mp rfl))
  have closedShape : LocalTyping [] captured (.field produced 9) inputType :=
    LocalTyping.field built
  have proc : LocalTyping [] captured (.var 0) fType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fType))
  have initialized : LocalTyping [] ctx initializer state :=
    LocalTyping.lam (LocalTyping.lam (LocalTyping.app proc
      (LocalTyping.check closedShape ((GroundCheck.accepts_iff _ _).mp rfl))))
  have constant : LocalTyping [] ctx peer state :=
    LocalTyping.lam (LocalTyping.lam LocalTyping.lit)
  have step : LocalTyping [] ctx identity (.arrow stateDemand state : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees state)))
  have observerState : LocalTyping [] (.parameter stateDemand::ctx) (.var 0) state :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees state))
  let nested := .parameter inputView :: .parameter stateDemand :: ctx
  let underInner := .parameter inputView :: nested
  have k : LocalTyping [] underInner (.var 0) inputType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees inputType))
  have result : LocalTyping [] underInner (.app (.var 0) (.lit (.bool true)))
      (.record (.cons 7 .int (.cons 8 .bool .nil)) : MonoTy) :=
    LocalTyping.app k (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .bool .bool).mp rfl))
  have field : LocalTyping [] underInner (.app (.var 0) (.lit (.bool true)))
      (.record (.cons 7 .int .nil) : MonoTy) :=
    LocalTyping.subsume result (RecordOrder.singletonProjection _ _ _ rfl)
  have innerTyped : LocalTyping [] nested inner fType :=
    LocalTyping.lam (LocalTyping.field field)
  have eitherTyped : LocalTyping [] nested either fType :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,inner),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl innerTyped
        (ArmsTyping.cons (locals := []) rfl innerTyped ArmsTyping.nil))
  have outerK : LocalTyping [] nested (.var 0) inputType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees inputType))
  have supplied : LocalTyping [] (.parameter stateDemand::ctx) invokingCallback fType :=
    LocalTyping.lam (LocalTyping.app eitherTyped
      (LocalTyping.check outerK ((GroundCheck.accepts_iff _ _).mp rfl)))
  have firstCall : LocalTyping [] (.parameter stateDemand::ctx)
      (.app (.var 0) (.lit (.int 1))) (.arrow fDemand .int : MonoTy) :=
    LocalTyping.app observerState (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .int .int).mp rfl))
  have observed : LocalTyping [] ctx observe (.arrow stateDemand .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.app firstCall
      (LocalTyping.check supplied ((GroundCheck.accepts_iff _ _).mp rfl)))
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons initialized
      (FieldsTyping.cons constant (FieldsTyping.cons step (FieldsTyping.cons observed FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))



#print axioms projected_callback_argument_has_independent_typing
private def exactPacket := (SharedSourceChecksC711.raw env program).bind GraphNormalize.working
open ConstraintLanguage
private def summary (s : Scheme) :=
  (s.parameters,s.bounds.length,(alphabet s).eraseDups.length,(saturate s).length,detectsConflict s)

theorem every_actual_emitted_row (s : Scheme)
    (_used : SharedSourceChecksC711.raw env program = some s) (type : MonoTy) :
    s.Instance type ↔ ∃ a : Assignment s.parameters,
      Model (saturate s) a ∧ s.body.subst a = type :=
  saturate_instance_exact s type

#print axioms every_actual_emitted_row
theorem raw_model_from_derivation (e : Env) (term : Expr) (s : Scheme)
    (hraw : SharedSourceChecksC711.raw e term = some s) (T : MonoTy)
    (typed : Typing e term T) :
    ∃ a : Assignment s.parameters, Model (saturate s) a ∧ Subtype (s.body.subst a) T := by
  unfold SharedSourceChecksC711.raw at hraw
  cases found : MixedMono.emit (n := MixedMono.bodyWidth e term) e (MixedMono.bank e term) [] 0 term with
  | none => simp [found] at hraw
  | some pack =>
    have shap : pack.needs = [] ∧ (⟨MixedMono.bodyWidth e term,pack.bounds,pack.body⟩ : Scheme) = s := by
      simpa [found] using hraw
    rcases shap with ⟨_empty,rfl⟩
    exact mixed_emission_has_saturated_model e term (MixedMono.bank e term)
      (MixedMono.bodyWidth e term) (MixedMono.bankEnough e term) pack found T typed

theorem actual_open_callback_has_saturated_model (s : Scheme)
    (hraw : SharedSourceChecksC711.raw env program = some s) :
    ∃ a : Assignment s.parameters, Model (saturate s) a :=
  let ⟨a,model,_⟩ := raw_model_from_derivation env program s hraw _
    projected_callback_argument_has_independent_typing
  ⟨a,model⟩

#print axioms raw_model_from_derivation
#print axioms actual_open_callback_has_saturated_model

private def variant (label : Nat) : Expr :=
  let receiver := Expr.lam (.field (.app (.var 0) (.lit (.bool true))) label)
  let choice := Expr.caseE (.lit .unit) [(.wildcard,receiver),(.wildcard,receiver)]
  let callback := Expr.lam (.app choice (.var 0))
  let newObserve := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) callback)
  Expr.lam (.app select (.record [(0,initializer),(1,peer),(2,identity),(3,newObserve)]))

open ConstraintLanguage

private abbrev P := Ty (Fin 31) .producer
private abbrev D := Ty (Fin 31) .demand
private abbrev pos (i : Fin 31) : P := .param i
private abbrev neg (i : Fin 31) : D := .param i

private abbrev rhsRows (label : Nat) : List (Bound (Fin 31)) :=
  [.accepts (.arrow (.inter (neg 10) (neg 12)) (.arrow (neg 6) (pos 5))) (neg 2),
   .accepts (.arrow .any (.arrow .any .int)) (neg 2),
   .accepts (pos 2) (neg 14), .accepts (pos 14) (neg 2),
   .accepts (pos 2) (neg 19), .accepts (pos 16) .int,
   .accepts (.arrow (.inter (neg 10) (neg 12)) (.arrow (neg 6) (pos 5))) (neg 3),
   .accepts (.arrow .any (.arrow .any .int)) (neg 3),
   .accepts (pos 3) (neg 14), .accepts (pos 14) (neg 3),
   .accepts (pos 3) (neg 19), .accepts (pos 16) .int,
   .subtype (pos 6) (.arrow (neg 4) (pos 5)),
   .accepts (pos 7) (neg 4),
   .subtype (pos 9) (.record (.cons 9 (pos 7) .nil)),
   .subtype (.record (.cons 9 (.arrow (neg 11)
     (.record (.cons 7 (pos 10) (.cons 8 (pos 11) .nil)))) .nil)) (pos 9),
   .subtype (.record (.cons 9 (.arrow (neg 13)
     (.record (.cons 7 (pos 12) (.cons 8 (pos 13) .nil)))) .nil)) (pos 9),
   .subtype (pos 18) (.arrow (neg 15) (pos 16)),
   .subtype (pos 19) (.arrow (neg 17) (pos 18)),
   .accepts .int (neg 17),
   .accepts (.arrow (neg 20) (pos 21)) (neg 15),
   .subtype (.arrow (neg 25) (pos 22)) (.arrow (neg 20) (pos 21)),
   .subtype (.arrow (neg 29) (pos 26)) (.arrow (neg 20) (pos 21)),
   .subtype (pos 24) (.record (.cons label (pos 22) .nil)),
   .subtype (pos 25) (.arrow (neg 23) (pos 24)),
   .accepts .bool (neg 23),
   .subtype (pos 28) (.record (.cons label (pos 26) .nil)),
   .subtype (pos 29) (.arrow (neg 27) (pos 28)),
   .accepts .bool (neg 27)]

private def extractRows (s : Scheme) : (n : Nat) × List (Bound (Fin n)) :=
  ⟨s.parameters,s.bounds⟩

private def checkedRows (label : Nat) : Option ((n : Nat) × List (Bound (Fin n))) :=
  ((SharedSourceChecksC711.raw env (variant label)).bind GraphNormalize.working).map extractRows

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem actual_normalized_rows_8 :
    checkedRows 8 = some ⟨31,rhsRows 8⟩ := by cbv

#print axioms actual_normalized_rows_8

private abbrev EmptyLe (p q : MonoTy) : Prop :=
  ∀ d, Accepts CastTable.empty q d → Accepts CastTable.empty p d

private theorem allToEmpty {p q : MonoTy} (h : Subtype p q) : EmptyLe p q :=
  h CastTable.empty

private theorem throughSlot {a : Assignment 31} (coherence : Intro.Compatible a)
    {i : Fin 31} {p : MonoTy} (h : Accepts CastTable.empty p (a .demand i)) :
    EmptyLe p (a .producer i) :=
  fun _d fits k obs needed => h k obs (coherence i CastTable.empty k obs (fits k obs needed))

private theorem empty_trans {p q r : MonoTy} (h : EmptyLe p q) (j : EmptyLe q r) :
    EmptyLe p r := fun d test => h d (j d test)

-- A bounded proof slice through one of the actual two branches. All
-- irrelevancies can remain in the normalized packet untouched.
theorem normalized_8_has_no_assignment (a : Assignment 31) (coherent : Intro.Compatible a)
    (valid : ∀ row ∈ rhsRows 8, Apply.Holds a row) : False := by
  let p (i : Fin 31) := a .producer i
  let d (i : Fin 31) := a .demand i
  let init : MonoTy := .arrow (.inter (d 10) (d 12)) (.arrow (d 6) (p 5))
  let inner : MonoTy := .arrow (d 20) (p 21)
  let recShape : MonoTy := .record (.cons 7 (p 10) (.cons 8 (p 11) .nil))
  let capture : MonoTy := .arrow (d 11) recShape
  have init2 : Accepts CastTable.empty init (d 2) :=
    valid (.accepts (.arrow (.inter (neg 10) (neg 12)) (.arrow (neg 6) (pos 5))) (neg 2))
      (by simp [rhsRows])
  have outerDoor : Accepts CastTable.empty (p 2) (d 19) :=
    valid (.accepts (pos 2) (neg 19)) (by simp [rhsRows])
  have callOuter : Subtype (p 19) (.arrow (d 17) (p 18)) :=
    valid (.subtype (pos 19) (.arrow (neg 17) (pos 18))) (by simp [rhsRows])
  have initCallable : EmptyLe init (.arrow (d 17) (p 18)) :=
    empty_trans (throughSlot coherent init2)
      (empty_trans (throughSlot coherent outerDoor) (allToEmpty callOuter))
  have initResult : EmptyLe (.arrow (d 6) (p 5)) (p 18) :=
    ((empty_arrow_order_iff _ _ _ _).mp initCallable).2
  have callInner : Subtype (p 18) (.arrow (d 15) (p 16)) :=
    valid (.subtype (pos 18) (.arrow (neg 15) (pos 16))) (by simp [rhsRows])
  have initResultCall := (empty_arrow_order_iff (d 6) (d 15) (p 5) (p 16)).mp
    (empty_trans initResult (allToEmpty callInner))
  have innerDoor : Accepts CastTable.empty inner (d 15) :=
    valid (.accepts (.arrow (neg 20) (pos 21)) (neg 15)) (by simp [rhsRows])
  have inner6 : Accepts CastTable.empty inner (d 6) := initResultCall.1 inner innerDoor
  have captureCall : Subtype (p 6) (.arrow (d 4) (p 5)) :=
    valid (.subtype (pos 6) (.arrow (neg 4) (pos 5))) (by simp [rhsRows])
  have sameCallback := (empty_arrow_order_iff (d 20) (d 4) (p 21) (p 5)).mp
    (empty_trans (throughSlot coherent inner6) (allToEmpty captureCall))
  have observedInt : Accepts CastTable.empty (p 16) .int :=
    valid (.accepts (pos 16) .int) (by simp [rhsRows])
  have result21 : Accepts CastTable.empty (p 21) .int :=
    sameCallback.2 _ (initResultCall.2 _ observedInt)

  have build9 : Subtype (.record (.cons 9 capture .nil)) (p 9) :=
    valid (.subtype (.record (.cons 9 (.arrow (neg 11)
      (.record (.cons 7 (pos 10) (.cons 8 (pos 11) .nil)))) .nil)) (pos 9)) (by simp [rhsRows])
  have select9 : Subtype (p 9) (.record (.cons 9 (p 7) .nil)) :=
    valid (.subtype (pos 9) (.record (.cons 9 (pos 7) .nil))) (by simp [rhsRows])
  have capture7 : Subtype capture (p 7) :=
    Records.subtype_of_field (by simp [CastExtension.fieldAt]) (Order.subtype_trans build9 select9)
  have input4 : Accepts CastTable.empty (p 7) (d 4) :=
    valid (.accepts (pos 7) (neg 4)) (by simp [rhsRows])
  have capture20 : Accepts CastTable.empty capture (d 20) :=
    sameCallback.1 _ (capture7 CastTable.empty _ input4)
  have chosen : Subtype (.arrow (d 25) (p 22)) inner :=
    valid (.subtype (.arrow (neg 25) (pos 22)) (.arrow (neg 20) (pos 21))) (by simp [rhsRows])
  have chosenFields := (empty_arrow_order_iff (d 25) (d 20) (p 22) (p 21)).mp (allToEmpty chosen)
  have capture25 : Accepts CastTable.empty capture (d 25) := chosenFields.1 _ capture20
  have result22 : Accepts CastTable.empty (p 22) .int := chosenFields.2 _ result21
  have localCall : Subtype (p 25) (.arrow (d 23) (p 24)) :=
    valid (.subtype (pos 25) (.arrow (neg 23) (pos 24))) (by simp [rhsRows])
  have chosenCall := (empty_arrow_order_iff (d 11) (d 23) recShape (p 24)).mp
    (empty_trans (throughSlot coherent capture25) (allToEmpty localCall))
  have bool23 : Accepts CastTable.empty .bool (d 23) :=
    valid (.accepts .bool (neg 23)) (by simp [rhsRows])
  have bool11 : Accepts CastTable.empty .bool (d 11) := chosenCall.1 _ bool23
  have proj8 : Subtype (p 24) (.record (.cons 8 (p 22) .nil)) :=
    valid (.subtype (pos 24) (.record (.cons 8 (pos 22) .nil))) (by simp [rhsRows])
  have rec8 : EmptyLe recShape (.record (.cons 8 (p 22) .nil)) :=
    empty_trans chosenCall.2 (allToEmpty proj8)
  have projected := (empty_record_iff
      (.cons 7 (p 10) (.cons 8 (p 11) .nil)) (.cons 8 (p 22) .nil)).mp rec8
  obtain ⟨stored,read,exact8⟩ := projected 8 (p 22) (by simp [CastExtension.fieldAt])
  have same : p 11 = stored := by simpa [CastExtension.fieldAt] using read
  subst stored
  have int11 : Accepts CastTable.empty (p 11) .int := exact8 _ result22
  have clash : Accepts CastTable.empty .bool .int := throughSlot coherent bool11 _ int11
  simpa [Probe.holdsAt,Probe.step,CastTable.empty] using clash 0 .int (Or.inl rfl)

theorem actual_8_untypable_generated_packet (s : Scheme)
    (generated : SharedSourceChecksC711.raw env (variant 8) = some s) :
    ¬ ∃ t, s.Instance t := by
  have fixed := actual_normalized_rows_8
  simp [checkedRows,generated] at fixed
  cases found : GraphNormalize.working s with
  | none => simp [found] at fixed
  | some t =>
    have same : extractRows t = ⟨31,rhsRows 8⟩ := by simpa [found] using fixed
    rintro original
    have normalized := (GraphNormalize.working_exact s).mpr original
    rw [found] at normalized
    rcases t with ⟨m,rows,body⟩
    have count : m = 31 := congrArg Sigma.fst same
    subst m
    have identical : rows = rhsRows 8 := by cases same; rfl
    subst rows
    obtain ⟨_,a,coherent,valid,_⟩ := normalized
    exact normalized_8_has_no_assignment a coherent (fun b used => by cases b <;> exact valid _ used)

#print axioms normalized_8_has_no_assignment
#print axioms actual_8_untypable_generated_packet

theorem actual_8_has_no_type (t : MonoTy) : ¬ Typing env (variant 8) t := by
  intro typed
  cases generated : SharedSourceChecksC711.raw env (variant 8) with
  | none =>
    have rows := actual_normalized_rows_8
    simp [checkedRows,generated] at rows
  | some packet =>
    obtain ⟨a,model,_⟩ := raw_model_from_derivation env (variant 8) packet generated t typed
    have instanceExists : packet.Instance (packet.body.subst a) :=
      (saturate_instance_exact packet _).mpr ⟨a,model,rfl⟩
    exact actual_8_untypable_generated_packet packet generated ⟨_,instanceExists⟩

-- This is about the actual returned value, obtained from the already
-- verified soundness of the unchanged entry, not from executing it.
theorem actual_8_infer_rejects : Impl.infer env (variant 8) = .error .untypable := by
  cases actual : Impl.infer env (variant 8) with
  | error error => cases error; rfl
  | ok result =>
    obtain ⟨⟨ty,member⟩,sound⟩ := Impl.implemented_returns_are_sound _ _ _ actual
    exact False.elim (actual_8_has_no_type ty (sound ty member))

theorem actual_7_is_typable : Typing env (variant 7) (.arrow .any .unit) :=
  projected_callback_argument_has_independent_typing

#print axioms actual_8_has_no_type
#print axioms actual_8_infer_rejects
#print axioms actual_7_is_typable
end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def directlyReceives {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .accepts _ (.param j) => decide (j=i)
  | _ => false

private def activePeelsFor (label : Nat) : Option (List Nat) :=
  (checkedRows label).map fun ⟨n,rows⟩ =>
    ((List.finRange n).filter fun i =>
      rows.any (directlyReceives i) && rows.all (peelableDemandBound i)).map Fin.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem actual_normalized_rows_7 :
    checkedRows 7 = some ⟨31,rhsRows 7⟩ := by cbv

theorem actual_packets_share_active_direct_demand_slots :
    activePeelsFor 7 = some [2,3,14,19] ∧ activePeelsFor 8 = some [2,3,14,19] := by
  unfold activePeelsFor
  rw [actual_normalized_rows_7,actual_normalized_rows_8]
  decide +kernel

#print axioms actual_normalized_rows_7
#print axioms actual_packets_share_active_direct_demand_slots

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def relays {n : Nat} (i : Fin n) : Bool :=
  i.val == 2 || i.val == 3 || i.val == 14

private def actualWorking (label : Nat) : Option Scheme :=
  (SharedSourceChecksC711.raw env (variant label)).bind GraphNormalize.working

private def relaySupported (label : Nat) : Option Bool :=
  (actualWorking label).map fun s =>
    s.bounds.all (blockRowGuard relays) && withoutViews (fun _ => relays) s.body

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem relay_block_is_supported_by_actual_emission :
    relaySupported 7 = some true ∧ relaySupported 8 = some true := by
  constructor <;> cbv

/-- This applies to the actual normalized packet, not just an induced
accepts-only subgraph with the other rows removed. -/
theorem normalized_callback_relay_elimination (label : Nat) (which : label = 7 ∨ label = 8)
    (s : Scheme) (read : actualWorking label = some s) (t : MonoTy) :
    s.Instance t ↔ ∃ base : Assignment s.parameters,
      Model (facts s) (canonicalBlock s.bounds relays base) ∧ s.body.subst base = t := by
  have cert : relaySupported label = some true := by
    rcases which with rfl | rfl
    · exact relay_block_is_supported_by_actual_emission.1
    · exact relay_block_is_supported_by_actual_emission.2
  unfold relaySupported at cert
  rw [read] at cert
  simp only [Option.map_some,Option.some.injEq,Bool.and_eq_true] at cert
  exact canonical_block_preserves_instances s relays
    (fun row inBounds => List.all_eq_true.mp cert.1 row inBounds) cert.2 t

#print axioms relay_block_is_supported_by_actual_emission
#print axioms normalized_callback_relay_elimination


/-- Connect the elimination to the real pre-normalization packet.
Normalization is used only at the strength of model existence. -/
theorem actual_callback_raw_elimination (label : Nat) (which : label = 7 ∨ label = 8)
    (raw normalized : Scheme)
    (made : SharedSourceChecksC711.raw env (variant label) = some raw)
    (normal : actualWorking label = some normalized) :
    (∃ t, raw.Instance t) ↔ ∃ base : Assignment normalized.parameters,
      Model (facts normalized) (canonicalBlock normalized.bounds relays base) := by
  have normalRaw : GraphNormalize.working raw = some normalized := by
    simpa [actualWorking,made] using normal
  have transfer := GraphNormalize.working_exact raw
  rw [normalRaw] at transfer
  change (∃ t, normalized.Instance t) ↔ ∃ t, raw.Instance t at transfer
  constructor
  · intro has
    obtain ⟨t,model⟩ := transfer.mpr has
    obtain ⟨a,keep,_⟩ := (normalized_callback_relay_elimination label which normalized normal t).mp model
    exact ⟨a,keep⟩
  · rintro ⟨a,model⟩
    exact transfer.mp ⟨normalized.body.subst a,
      (normalized_callback_relay_elimination label which normalized normal _).mpr ⟨a,model,rfl⟩⟩

#print axioms actual_callback_raw_elimination

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def widerRelays {n : Nat} (i : Fin n) : Bool :=
  [2,3,6,14,16,19,25,29].contains i.val

private abbrev resultShape : AnnotationTy Empty := .record [(7,.int),(8,.bool)]
private abbrev closureShape : AnnotationTy Empty := .arrow .bool resultShape
private abbrev receiverShape : AnnotationTy Empty := .arrow closureShape .int

private def outsideFixture {n : Nat} (p : Polarity) (i : Fin n) : Ty Empty p :=
  let chosen : AnnotationTy Empty :=
    match i.val with
    | 4 | 7 | 20 => closureShape
    | 9 => .record [(9,closureShape)]
    | 11 | 13 | 23 | 27 => .bool
    | 15 => receiverShape
    | 18 => .arrow receiverShape .int
    | 24 | 28 => resultShape
    | 5 | 10 | 12 | 17 | 21 | 22 | 26 => .int
    | _ => .any
  chosen.toTy p

private theorem fixture_coherent {n : Nat} :
    OutsideCoherent (widerRelays (n := n)) (outsideFixture (n := n)) := by
  intro i _ c k q seen
  unfold outsideFixture at *
  exact (AnnotationViews.holds_eq _ _ _ _).mpr seen

private def evaluatedFibre (label : Nat) : Option Bool :=
  (checkedRows label).bind fun ⟨n,rows⟩ =>
    checkBlockFibre ⟨n,rows,.any⟩ widerRelays outsideFixture

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem actual_fixed_outside_fibre_verdicts :
    evaluatedFibre 7 = some true ∧ evaluatedFibre 8 = some false := by
  unfold evaluatedFibre
  rw [actual_normalized_rows_7,actual_normalized_rows_8]
  decide +kernel

private theorem actual_fibre_reads (label : Nat) (s : Scheme) (found : actualWorking label = some s) :
    evaluatedFibre label = checkBlockFibre s widerRelays outsideFixture := by
  unfold evaluatedFibre checkedRows actualWorking at *
  rw [found]
  rcases s with ⟨n,rows,body⟩
  rfl

theorem actual_7_fixed_outside_has_model (s : Scheme) (found : actualWorking 7 = some s) :
    ∃ a : Assignment s.parameters, keepsOutside widerRelays outsideFixture a ∧ Model (facts s) a := by
  have result := actual_fibre_reads 7 s found
  rw [actual_fixed_outside_fibre_verdicts.1] at result
  exact (check_block_fibre_exact s widerRelays outsideFixture fixture_coherent true result.symm).mp rfl

theorem actual_8_fixed_outside_is_impossible (s : Scheme) (found : actualWorking 8 = some s) :
    ¬ ∃ a : Assignment s.parameters, keepsOutside widerRelays outsideFixture a ∧ Model (facts s) a := by
  have result := actual_fibre_reads 8 s found
  rw [actual_fixed_outside_fibre_verdicts.2] at result
  exact fun yes => Bool.noConfusion
    ((check_block_fibre_exact s widerRelays outsideFixture fixture_coherent false result.symm).mpr yes)

#print axioms actual_fixed_outside_fibre_verdicts
#print axioms actual_7_fixed_outside_has_model
#print axioms actual_8_fixed_outside_is_impossible

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def nestedOutput (acceptance : Bool) (tail : MonoTy) (left : MonoTy) : OutputNetwork 3 :=
  ⟨[((0,.record (.cons 7 (.arrow .int (.record (.cons 9 (.arrow .bool tail) .nil))) .nil)),true),
      ((1,left),false),((2,.bool),true)],
    [(⟨0,[.field 7,.call (.slot 1),.field 9,.call (.slot 2)],0⟩,acceptance)],
    []⟩

private def nestedOutputScheme (acceptance : Bool) (tail : MonoTy) (left : MonoTy) : Scheme :=
  ⟨3,(nestedOutput acceptance tail left).bounds,.param 0⟩

/-- The same nested cycle is satisfiable as a subtype obligation but not
as an application when the argument's positive value is Bool. In the
first case its negative view can remain bottom. -/
theorem nested_output_modes_differ :
    checkOutputNetwork (nestedOutput false .never .bool) = true ∧
      checkOutputNetwork (nestedOutput true .never .bool) = false := by decide +kernel

theorem nested_subtype_cycle_has_finite_model :
    ∃ t, (nestedOutputScheme false .never .bool).Instance t :=
  (check_output_network_exact _ _).mp nested_output_modes_differ.1

theorem nested_application_guard_is_impossible :
    ¬ ∃ t, (nestedOutputScheme true .never .bool).Instance t := by
  intro has
  exact Bool.false_ne_true (nested_output_modes_differ.2 ▸ (check_output_network_exact _ _).mpr has)

theorem reconstructed_input_keeps_signed_views :
    solveOutputNetwork (nestedOutput false .never .bool) .producer 1 = .bool ∧
      solveOutputNetwork (nestedOutput false .never .bool) .demand 1 = .never := by decide +kernel

theorem nested_application_cycle_with_matching_guard_has_model :
    ∃ t, (nestedOutputScheme true .never .int).Instance t :=
  (check_output_network_exact _ _).mp (by decide +kernel)

theorem replacing_the_bottom_tail_closes_no_finite_cycle :
    ¬ ∃ t, (nestedOutputScheme false .any .bool).Instance t := by
  intro has
  have error : checkOutputNetwork (nestedOutput false .any .bool) = false := by decide +kernel
  exact Bool.false_ne_true (error ▸ (check_output_network_exact _ _).mpr has)

#print axioms nested_output_modes_differ
#print axioms nested_subtype_cycle_has_finite_model
#print axioms nested_application_guard_is_impossible
#print axioms reconstructed_input_keeps_signed_views
#print axioms nested_application_cycle_with_matching_guard_has_model
#print axioms replacing_the_bottom_tail_closes_no_finite_cycle

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

/-- Test the literal statement from the original public self-application
entry, and independently decide that exact returned scheme. -/
theorem original_self_application_scheme_uses_guarded_decision :
    Impl.infer ⟨[],[]⟩ LexicalWitness.selfApplication = .ok LexicalWitness.selfScheme ∧
    checkWrittenOutputGraph LexicalWitness.selfScheme = some true ∧
    LexicalWitness.selfScheme.Instance (.arrow (.inter .int (.arrow .int .bool)) .bool) :=
  ⟨by
    have lexical := AliasRoutes.certifiedLexical_retains_original _ _ _
      LexicalWitness.self_application_returns
    change AliasRoutes.certifiedLexical ⟨[],[]⟩ LexicalWitness.selfApplication =
      some LexicalWitness.selfScheme at lexical
    have fast : Impl.inferFast ⟨[],[]⟩ LexicalWitness.selfApplication = .error .untypable := rfl
    exact Impl.keepBase _ _ _ (by simp only [Impl.inferBase,fast,lexical]),
    by decide +kernel,LexicalWitness.self_application_has_finite_instance⟩

theorem written_nested_output_modes :
    checkWrittenOutputGraph (nestedOutputScheme false .never .bool) = some true ∧
    checkWrittenOutputGraph (nestedOutputScheme true .never .bool) = some false ∧
    checkWrittenOutputGraph (nestedOutputScheme false .any .bool) = some false := by decide +kernel

theorem output_only_check_misses_the_open_argument_guard :
    detectsOutputConflict (nestedOutputScheme true .never .bool) = false ∧
    checkWrittenOutputGraph (nestedOutputScheme true .never .bool) = some false := by decide +kernel

private def atomicAlternatives : OutputNetwork 1 :=
  ⟨[((0,.int),false),((0,.bool),false)],[],[]⟩

/-- The chosen observational maximum is not a valid replacement of the
scheme's returned type. This failure occurs already with two atoms,
at a nonempty cast table. -/
theorem canonical_output_instance_need_not_cover_every_instance :
    solveOutputNetwork atomicAlternatives .producer 0 = .any ∧
      (⟨1,atomicAlternatives.bounds,.param 0⟩ : Scheme).Instance (.union .int .bool) ∧
      ¬ Subtype (solveOutputNetwork atomicAlternatives .producer 0) (.union .int .bool) := by
  let tree : AtomUnionOrder.AtomTree := .fork (.atom .int) (.atom .bool)
  have canonical : solveOutputNetwork atomicAlternatives .producer 0 = .any := by decide +kernel
  refine ⟨canonical,?_,?_⟩
  · let a : Assignment 1 := fun p _ => match p with
      | .producer => .union .int .bool
      | .demand => .never
    refine ⟨a,fun _ c k q _ => FunctionOrder.neverProbe c k q,?_,rfl⟩
    intro b used
    change b ∈ [Bound.subtype .int (.param (0 : Fin 1)),Bound.subtype .bool (.param (0 : Fin 1))] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact AtomUnionOrder.atom_member_subtype tree .int (by decide)
    · exact AtomUnionOrder.atom_member_subtype tree .bool (by decide)
  · rw [canonical]
    intro bad
    exact Bool.false_ne_true ((AtomUnionOrder.check_exact .any tree).mpr bad)

#print axioms original_self_application_scheme_uses_guarded_decision
#print axioms written_nested_output_modes
#print axioms output_only_check_misses_the_open_argument_guard
#print axioms canonical_output_instance_need_not_cover_every_instance

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

/-- Soundness of the actual raw emitter, without assuming that the
old witness gate ran or selected a certificate. -/
theorem raw_instance_is_typed (e : Env) (term : Expr) (s : Scheme)
    (emitted : SharedSourceChecksC711.raw e term = some s)
    (T : MonoTy) (member : s.Instance T) :
    Typing e term T := by
  unfold SharedSourceChecksC711.raw at emitted
  cases seen : MixedMono.emit (n := MixedMono.bodyWidth e term) e (MixedMono.bank e term) [] 0 term with
  | none => simp [seen] at emitted
  | some pack =>
    have exactPacket : pack.needs = [] ∧
        (⟨MixedMono.bodyWidth e term,pack.bounds,pack.body⟩ : Scheme) = s := by
      simpa [seen] using emitted
    rcases exactPacket with ⟨empty,rfl⟩
    obtain ⟨a,compatible,rows,rfl⟩ := member
    exact MixedMono.emit_sound e _ a compatible term [] [] _ 0 pack .base seen
      (fun b hb => by cases b <;> exact rows _ hb) (by simp [empty])

/-- For a packet actually emitted from the source, general guarded
saturation decides typability whenever that packet is read. It does
not change the public entry point or replace the symbolic scheme. -/
theorem guarded_actual_typability (e : Env) (term : Expr) (s : Scheme)
    (emitted : SharedSourceChecksC711.raw e term = some s)
    (g : OutputNetwork (prepareWrittenOutput s).parameters)
    (read : readOutputNetwork (prepareWrittenOutput s) = some g) :
    checkWrittenOutputGraph s = some true ↔ ∃ T, Typing e term T := by
  have verdict := check_written_output_graph_on_readable s g read
  rw [verdict,Option.some.injEq,check_written_output_graph_exact s _ verdict]
  refine ⟨fun ⟨t,proof⟩ => ⟨t,raw_instance_is_typed e term s emitted t proof⟩,?_⟩
  intro ⟨T,typed⟩
  obtain ⟨a,checked,_⟩ := raw_model_from_derivation e term s emitted T typed
  exact ⟨s.body.subst a,(saturate_instance_exact s _).mpr ⟨a,checked,rfl⟩⟩

/-- Keep all instances, not a selected satisfying assignment: this
coverage is the step needed for the principal scheme statement. -/
theorem original_raw_scheme_covers_exactly (e : Env) (term : Expr) (s : Scheme)
    (emitted : SharedSourceChecksC711.raw e term = some s) (T : MonoTy) :
    Typing e term T ↔ ∃ U, s.Instance U ∧ Subtype U T := by
  constructor
  · intro typed
    obtain ⟨a,checked,lower⟩ := raw_model_from_derivation e term s emitted T typed
    exact ⟨s.body.subst a,(saturate_instance_exact s _).mpr ⟨a,checked,rfl⟩,lower⟩
  · rintro ⟨U,member,lower⟩
    exact LocalTyping.subsume (raw_instance_is_typed e term s emitted U member) lower

#print axioms raw_instance_is_typed
#print axioms guarded_actual_typability
#print axioms original_raw_scheme_covers_exactly

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def doubleGuard (slot : AnnotationTy (Fin 2)) : AnnotationTy (Fin 2) :=
  .arrow (.arrow slot .bool) .int

private def covariantGuardScheme (acceptance : Bool) (seed : Ty (Fin 2) .producer) : Scheme :=
  let given := .arrow ((doubleGuard .int).toTy .demand) .never
  let head : Bound (Fin 2) :=
    if acceptance then .accepts (.param 0) (.arrow ((doubleGuard (.param 1)).toTy .producer) (.param 0))
    else .subtype (.param 0) (.arrow ((doubleGuard (.param 1)).toTy .demand) (.param 0))
  ⟨2,[.accepts given (.param 0),.subtype seed (.param 1),head],.param 0⟩

/-- The argument slot is under two domain crossings. The generic signed
variance test, not a bespoke callback pattern, accepts this written
higher-order guard. Changing its positive Bool seed changes the answer. -/
theorem two_domain_crossings_use_the_same_solver :
    checkWrittenOutputGraph (covariantGuardScheme false .bool) = some true ∧
    checkWrittenOutputGraph (covariantGuardScheme true .bool) = some false ∧
    checkWrittenOutputGraph (covariantGuardScheme true .int) = some true := by decide +kernel

private def negativeGuardScheme : Scheme :=
  ⟨2,[.accepts (.arrow (.arrow .int .bool) .never) (.param 0),
    .accepts (.param 0) (.arrow (.arrow (.param 1) .bool) (.param 0))],.param 0⟩

/-- The previously open negative occurrence now adds a closed input
arrival in the same finite solver. It is no longer necessary to freeze
that slot just to determine that this packet has a model. -/
theorem one_negative_crossing_now_derives_input :
    checkWrittenOutputGraph negativeGuardScheme = some true := by decide +kernel

#print axioms two_domain_crossings_use_the_same_solver
#print axioms one_negative_crossing_now_derives_input

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def composedCalls : Expr :=
  .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
private def projectedCall : Expr :=
  .lam (.lam (.app (.field (.var 1) 11) (.var 0)))
private def impossibleCall : Expr :=
  .lam (.app (.lit (.int 1)) (.var 0))

theorem actual_open_calls_reach_the_shared_decision :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ composedCalls).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ projectedCall).bind checkWrittenOutputGraph) = some true :=
  by decide +kernel

theorem raw_output_conflict_excludes_typing (e : Env) (term : Expr) (s : Scheme)
    (emitted : SharedSourceChecksC711.raw e term = some s)
    (hit : detectsOutputConflict s = true) (t : MonoTy) : ¬ Typing e term t := by
  intro typed
  obtain ⟨a,model,_⟩ := raw_model_from_derivation e term s emitted t typed
  exact detects_output_conflict_sound _ hit _ ((saturate_instance_exact s _).mpr ⟨a,model,rfl⟩)

theorem actual_closed_nonfunction_is_rejected_by_output_observation (t : MonoTy) :
    ¬ Typing ⟨[],[]⟩ impossibleCall t := by
  have recognized : ((SharedSourceChecksC711.raw ⟨[],[]⟩ impossibleCall).map detectsOutputConflict) = some true :=
    by decide +kernel
  cases h : SharedSourceChecksC711.raw ⟨[],[]⟩ impossibleCall with
  | none => simp [h] at recognized
  | some s =>
    exact raw_output_conflict_excludes_typing _ _ _ h (by simpa [h] using recognized) t

#print axioms actual_open_calls_reach_the_shared_decision
#print axioms raw_output_conflict_excludes_typing
#print axioms actual_closed_nonfunction_is_rejected_by_output_observation

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def openCalleeOnly (i : Fin 2) : Bool := i.val == 0
private def fixedArgument (isInt : Bool) : Assignment 2 :=
  fun _ _ => if isInt then .int else .bool

private theorem fixed_argument_coherent (isInt : Bool) :
    OutsideCoherent openCalleeOnly (fixedArgument isInt) := by
  intro i outside c k q observed
  cases isInt <;> cases k <;> cases q <;> exact observed

/-- The unsupported open negative occurrence can be dealt with in an
exterior fibre; this computes the two original fibres, not the global
existence statement with the argument still varying. -/
theorem fixed_negative_input_fibres_are_different :
    checkWrittenOutputFibre negativeGuardScheme openCalleeOnly (fixedArgument true) = some true ∧
    checkWrittenOutputFibre negativeGuardScheme openCalleeOnly (fixedArgument false) = some false := by
  decide +kernel

theorem fixed_negative_input_fibres_original :
    (∃ a, keepsOutside openCalleeOnly (fixedArgument true) a ∧ Model (facts negativeGuardScheme) a) ∧
      ¬ (∃ a, keepsOutside openCalleeOnly (fixedArgument false) a ∧ Model (facts negativeGuardScheme) a) := by
  refine ⟨(check_written_output_fibre_exact _ _ _ (fixed_argument_coherent true) _
    fixed_negative_input_fibres_are_different.1).mp rfl,?_⟩
  intro wouldFit
  exact Bool.false_ne_true ((check_written_output_fibre_exact _ _ _ (fixed_argument_coherent false) _
    fixed_negative_input_fibres_are_different.2).mpr wouldFit)

#print axioms fixed_negative_input_fibres_are_different
#print axioms fixed_negative_input_fibres_original

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def derivativeCascade (lastDemand : Ty (Fin 4) .demand) : Scheme :=
  let second : Ty (Fin 4) .producer := .arrow (.arrow .bool .int) .never
  let first : Ty (Fin 4) .producer :=
    .record (.cons 7 (.arrow (.arrow second .bool) .never) .nil)
  ⟨4,[
    .subtype first (.param 0),
    .accepts (.param 0) (.record (.cons 7 (.arrow (.arrow (.param 1) .bool) (.param 0)) .nil)),
    .accepts (.param 1) (.arrow (.arrow (.param 2) .int) (.param 1)),
    .accepts (.param 2) (.param 3),
    .accepts (.param 3) lastDemand
  ],.param 3⟩

/-- The original closed source appears only at the first slot. A negative
arrival from the first call becomes the producer of the second call; that
call's input derivative forces Bool in the final signed component. -/
theorem nested_input_derivative_cascade_decides :
    checkWrittenOutputGraph (derivativeCascade .bool) = some true ∧
    checkWrittenOutputGraph (derivativeCascade .int) = some false := by decide +kernel

theorem nested_input_derivative_cascade_original :
    (∃ t, (derivativeCascade .bool).Instance t) ∧ ¬ ∃ t, (derivativeCascade .int).Instance t := by
  refine ⟨(check_written_output_graph_exact _ _ nested_input_derivative_cascade_decides.1).mp rfl,?_⟩
  intro impossible
  exact Bool.false_ne_true ((check_written_output_graph_exact _ _ nested_input_derivative_cascade_decides.2).mpr impossible)

theorem nested_input_derivative_cascade_witness :
    ((readOutputNetwork (derivativeCascade .bool)).map
      (fun net => solveOutputNetwork net .producer (show Fin (derivativeCascade .bool).parameters from (3 : Fin 4)))) = some .bool :=
  by decide +kernel

#print axioms nested_input_derivative_cascade_decides
#print axioms nested_input_derivative_cascade_original
#print axioms nested_input_derivative_cascade_witness

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def higherOrderIdentityArgument : Expr :=
  .lam (.app (.var 0) (.lam (.var 0)))

private def untypedClosedApplication : Expr :=
  .app (.lit (.int 1)) (.lam (.var 0))

private def closedArgumentEnv : Env :=
  ⟨[⟨0,.arrow (.arrow .int .bool) .int⟩],[]⟩

private def higherOrderClosedConsumer (retBool : Bool) : Expr :=
  .app (.var 0) (.lam (if retBool then .lit (.bool true) else .lit (.int 0)))

/-- Changing only an anonymous function's result switches typability at
a fixed input signature. The signature and both operands are emitted by
the original source emitter. The same checker handles the variable
callee with an open identity argument and a nonfunction negative control. -/
theorem real_higher_order_calls_use_one_decision :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ higherOrderIdentityArgument).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw closedArgumentEnv (higherOrderClosedConsumer true)).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw closedArgumentEnv (higherOrderClosedConsumer false)).bind checkWrittenOutputGraph) = some false ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ untypedClosedApplication).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem actual_raw_decision_exact (e : Env) (term : Expr) (answer : Bool)
    (decision : (SharedSourceChecksC711.raw e term).bind checkWrittenOutputGraph = some answer) :
    answer = true ↔ ∃ T, Typing e term T := by
  cases h : SharedSourceChecksC711.raw e term with
  | none => simp [h] at decision
  | some s =>
    have seen : checkWrittenOutputGraph s = some answer := by simpa [h] using decision
    rw [check_written_output_graph_exact s _ seen]
    constructor
    · rintro ⟨t,member⟩
      exact ⟨t,raw_instance_is_typed e term s h t member⟩
    · rintro ⟨T,typed⟩
      obtain ⟨t,member,_⟩ := (original_raw_scheme_covers_exactly e term s h T).mp typed
      exact ⟨t,member⟩

theorem real_higher_order_call_typability :
    (∃ T, Typing ⟨[],[]⟩ higherOrderIdentityArgument T) ∧
    (∃ T, Typing closedArgumentEnv (higherOrderClosedConsumer true) T) ∧
    (¬ ∃ T, Typing closedArgumentEnv (higherOrderClosedConsumer false) T) ∧
    (¬ ∃ T, Typing ⟨[],[]⟩ untypedClosedApplication T) := by
  obtain ⟨a,b,c,d⟩ := real_higher_order_calls_use_one_decision
  refine ⟨(actual_raw_decision_exact _ _ _ a).mp rfl,(actual_raw_decision_exact _ _ _ b).mp rfl,?_,?_⟩
  · exact fun impossible => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ c).mpr impossible)
  · exact fun impossible => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ d).mpr impossible)

#print axioms real_higher_order_calls_use_one_decision
#print axioms actual_raw_decision_exact
#print axioms real_higher_order_call_typability

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def suppliedFieldComparison (allCasts good : Bool) : Scheme :=
  let source : Ty (Fin 1) .producer := .record (.cons 4 (.param 0) .nil)
  let seed : Ty (Fin 1) .producer := if good then .int else .bool
  ⟨1, [.subtype seed (.param 0),
    if allCasts then .subtype source (.record (.cons 4 .int .nil))
    else .accepts source (.record (.cons 4 .int .nil))],source⟩

private def demandedFieldComparison (good : Bool) : Scheme :=
  ⟨2, [.accepts (.record (.cons 4 .int (.cons 5 .bool .nil)))
      (.inter (.record (.cons 4 (.param 0) .nil)) (.record (.cons 5 (.param 1) .nil))),
    .accepts (.param 0) .int,
    .accepts (.param 1) (if good then .bool else .int)],
    .record (.cons 4 (.param 0) (.cons 5 (.param 1) .nil))⟩

/-- Neither direction needs open structured values to be guessed. A
closed requirement forces facts about an open source; a closed source
forces facts about an open intersection of demands. In each direction,
a different closed atom obstructs the original comparison. -/
theorem structured_one_sided_comparisons_use_same_decision :
    checkWrittenOutputGraph (suppliedFieldComparison false true) = some true ∧
    checkWrittenOutputGraph (suppliedFieldComparison false false) = some false ∧
    checkWrittenOutputGraph (suppliedFieldComparison true true) = some true ∧
    checkWrittenOutputGraph (suppliedFieldComparison true false) = some false ∧
    checkWrittenOutputGraph (demandedFieldComparison true) = some true ∧
    checkWrittenOutputGraph (demandedFieldComparison false) = some false := by
  decide +kernel

#print axioms structured_one_sided_comparisons_use_same_decision

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def openCalleeIdentity : Expr :=
  .app (.lam (.var 0)) (.lit (.int 1))

private def frozenBoolFunction : Env := ⟨[⟨0,.arrow .bool .int⟩],[]⟩

private def openCalleeWithRigidRequirement (isBool : Bool) : Expr :=
  .app (.lam (.app (.var 1) (.var 0)))
    (.lit (if isBool then .bool true else .int 1))

/-- The callee may itself be a written open lambda. The same decision
reads the original emitter packet both with and without a closed input
matching the callee's internally derived demand. -/
theorem actual_open_callees_use_one_decision :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ openCalleeIdentity).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw frozenBoolFunction (openCalleeWithRigidRequirement true)).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw frozenBoolFunction (openCalleeWithRigidRequirement false)).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem actual_open_callees_typed_exactly :
    (∃ T, Typing ⟨[],[]⟩ openCalleeIdentity T) ∧
    (∃ T, Typing frozenBoolFunction (openCalleeWithRigidRequirement true) T) ∧
    ¬ (∃ T, Typing frozenBoolFunction (openCalleeWithRigidRequirement false) T) := by
  obtain ⟨a,b,c⟩ := actual_open_callees_use_one_decision
  refine ⟨(actual_raw_decision_exact _ _ _ a).mp rfl,(actual_raw_decision_exact _ _ _ b).mp rfl,?_⟩
  exact fun impossible => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ c).mpr impossible)

#print axioms actual_open_callees_use_one_decision
#print axioms actual_open_callees_typed_exactly

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def mixedOpenCut (secondary : Bool) : Scheme :=
  let positive : Ty (Fin 3) .producer := .record (.cons 7 (.param 1) .nil)
  let accepting : Ty (Fin 3) .producer := .record (.cons 7 (.param 2) .nil)
  ⟨3,[
    .subtype .bool (.param 1),
    .subtype (if secondary then .bool else .int) (.param 2),
    .subtype positive (.param 0),
    .accepts accepting (.param 0),
    .accepts (.param 0) (.record (.cons 7 .bool .nil))],.param 0⟩

/-- The eliminated slot is shared by two open structured sources with
different input relations. It is also present in the original result.
No witness picked by the decision replaces that result scheme. -/
theorem mixed_open_cut_decides_original :
    checkWrittenOutputGraph (mixedOpenCut true) = some true ∧
    checkWrittenOutputGraph (mixedOpenCut false) = some false := by
  decide +kernel

theorem mixed_open_cut_models_original :
    (∃ t, (mixedOpenCut true).Instance t) ∧ ¬ ∃ t, (mixedOpenCut false).Instance t := by
  exact ⟨(check_written_output_graph_exact _ _ mixed_open_cut_decides_original.1).mp rfl,
    fun impossible => Bool.false_ne_true ((check_written_output_graph_exact _ _ mixed_open_cut_decides_original.2).mpr impossible)⟩

/-- Bare acceptance of a common atom union cannot be promoted to
all-cast subtyping to that union. Replacing the accepting inputs by
ordinary subtype inputs would prove a false cut rule. -/
theorem mixed_cut_needs_all_cast_bridge :
    (Subtype (.union .int .bool) (.union .int .bool)) ∧
    ¬ (∃ p d, CutInterior [] [.union .int .bool] p d ∧
      (∀ q ∈ [(.union .int .bool : MonoTy)], Subtype p q) ∧
      (∀ e ∈ ([] : List Demand), Accepts CastTable.empty p e)) := by
  refine ⟨Order.subtype_refl _,fun h => ?_⟩
  have via := ((signed_cut_exact [] [.union .int .bool] [.union .int .bool] []).mp h).1
    (.union .int .bool) List.mem_cons_self
  have rigid : signedCutBridge [.union .int .bool] = .any := by decide +kernel
  have neverMistake := canonical_output_instance_need_not_cover_every_instance.2.2
  apply neverMistake
  rw [canonical_output_instance_need_not_cover_every_instance.1]
  rw [rigid] at via
  exact via.2

#print axioms mixed_open_cut_decides_original
#print axioms mixed_open_cut_models_original
#print axioms mixed_cut_needs_all_cast_bridge

private def returnedIdentity : Expr := .app (.lam (.var 0)) (.lam (.var 0))

theorem actual_returned_identity_uses_common_cut :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ returnedIdentity).bind checkWrittenOutputGraph) = some true := by
  decide +kernel

#print axioms actual_returned_identity_uses_common_cut


private def identityConsumer (same : Bool) : Env :=
  ⟨[⟨0,.arrow (.arrow .bool (if same then .bool else .int)) .unit⟩],[]⟩
private def consumesReturnedIdentity : Expr := .app (.var 0) returnedIdentity

theorem returned_identity_is_checked_against_the_original_signature :
    ((SharedSourceChecksC711.raw (identityConsumer true) consumesReturnedIdentity).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw (identityConsumer false) consumesReturnedIdentity).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem raw_open_application_typability_exact_controls :
    (∃ t, Typing ⟨[],[]⟩ returnedIdentity t) ∧
    (∃ t, Typing (identityConsumer true) consumesReturnedIdentity t) ∧
    ¬ (∃ t, Typing (identityConsumer false) consumesReturnedIdentity t) := by
  obtain ⟨a,b⟩ := returned_identity_is_checked_against_the_original_signature
  exact ⟨(actual_raw_decision_exact _ _ _ actual_returned_identity_uses_common_cut).mp rfl,
    (actual_raw_decision_exact _ _ _ a).mp rfl,
    fun h => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ b).mpr h)⟩

#print axioms returned_identity_is_checked_against_the_original_signature
#print axioms raw_open_application_typability_exact_controls

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def observeOpenRecord (label : Nat) : Expr :=
  .field (.app (.lam (.record [(7,.var 0)])) (.lit (.bool true))) label

private def openRecordConsumer (hasBool : Bool) : Env :=
  ⟨[⟨0,.arrow (if hasBool then .bool else .int) .unit⟩],[]⟩

theorem open_record_field_and_demand_share_the_cut :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ (observeOpenRecord 7)).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ (observeOpenRecord 8)).bind checkWrittenOutputGraph) = some false ∧
    ((SharedSourceChecksC711.raw (openRecordConsumer true) (.app (.var 0) (observeOpenRecord 7))).bind
      checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw (openRecordConsumer false) (.app (.var 0) (observeOpenRecord 7))).bind
      checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem open_record_field_typability_exact_controls :
    (∃ t, Typing ⟨[],[]⟩ (observeOpenRecord 7) t) ∧
    (¬ ∃ t, Typing ⟨[],[]⟩ (observeOpenRecord 8) t) ∧
    (∃ t, Typing (openRecordConsumer true) (.app (.var 0) (observeOpenRecord 7)) t) ∧
    (¬ ∃ t, Typing (openRecordConsumer false) (.app (.var 0) (observeOpenRecord 7)) t) := by
  obtain ⟨a,b,c,d⟩ := open_record_field_and_demand_share_the_cut
  exact ⟨(actual_raw_decision_exact _ _ _ a).mp rfl,
    fun h => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ b).mpr h),
    (actual_raw_decision_exact _ _ _ c).mp rfl,
    fun h => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ d).mpr h)⟩

/-- An arbitrary replacement by the greatest demand is not valid through
the contravariant input on the producer's left. This is why the cut
checks relative signed occurrence, not just an open-name list. -/
theorem naked_observation_growth_does_not_allow_wrong_variance :
    (Accepts CastTable.empty .int .any) ∧
    (Subtype (.arrow .any .bool) (.arrow .any .bool)) ∧
    ¬ Subtype (.arrow .int .bool) (.arrow .any .bool) := by
  refine ⟨FunctionOrder.acceptsAny _ _,Order.subtype_refl _,fun h => ?_⟩
  have bad := FunctionOrder.sub_arrow_accepts_argument (arg:=.bool) h (FunctionOrder.acceptsAny _ _)
  exact Bool.false_ne_true ((GroundCheck.accepts_iff .bool .int).mpr bad)

#print axioms open_record_field_and_demand_share_the_cut
#print axioms open_record_field_typability_exact_controls
#print axioms naked_observation_growth_does_not_allow_wrong_variance

end Yulang.Goal.TwoSymbolicHopsFrontier

namespace Yulang.Goal.TwoSymbolicHopsFrontier

open ConstraintLanguage

private def appliedReturnedIdentity : Expr :=
  .app returnedIdentity (.lit (.int 1))
private def calledIntegerResult : Expr :=
  .app appliedReturnedIdentity (.lit (.bool true))

theorem actual_open_return_goes_back_into_the_common_solver :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ appliedReturnedIdentity).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ calledIntegerResult).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem actual_open_return_typability_exact_controls :
    (∃ t, Typing ⟨[],[]⟩ appliedReturnedIdentity t) ∧
    ¬ (∃ t, Typing ⟨[],[]⟩ calledIntegerResult t) := by
  obtain ⟨can,cannot⟩ := actual_open_return_goes_back_into_the_common_solver
  exact ⟨(actual_raw_decision_exact _ _ _ can).mp rfl,
    fun impossible => Bool.false_ne_true ((actual_raw_decision_exact _ _ _ cannot).mpr impossible)⟩

private def twoReturnConsumers (matching : Bool) : Scheme :=
  ⟨4, [
    .accepts (.arrow .any (.param 1)) (.param 0),
    .accepts (.arrow .any .int) (.param 0),
    .subtype (.param 0) (.arrow .never (.param 2)),
    .subtype (.param 0) (.arrow .never (.param 3)),
    .subtype .int (.param 1),
    .accepts (.param 2) .int,
    .accepts (.param 3) (if matching then .int else .bool)
   ],.record (.cons 2 (.param 2) (.cons 3 (.param 3) .nil))⟩

/-- Both full-cast return bounds of one mixed frontier must survive the
projection into one linked return port, even if only one consumer fails. -/
theorem exact_open_return_keeps_both_consumers :
    checkWrittenOutputGraph (twoReturnConsumers true) = some true ∧
    checkWrittenOutputGraph (twoReturnConsumers false) = some false := by
  decide +kernel

#print axioms actual_open_return_goes_back_into_the_common_solver
#print axioms actual_open_return_typability_exact_controls
#print axioms exact_open_return_keeps_both_consumers

end Yulang.Goal.TwoSymbolicHopsFrontier


namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

private def openIdentity : Expr := .lam (.var 0)
private def selfCaller : Expr := .lam (.app (.var 0) (.var 0))
private def sharedSelfCall : Expr := .app selfCaller openIdentity
private def invalidSelfSource : Expr := .app selfCaller (.lit (.int 1))

/-- Both examples start with the actual source generator, not a handwritten
approximation. The ordinary identity supplies the two views of the call. -/
theorem shared_self_call_decided :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ sharedSelfCall).bind checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ (.letE sharedSelfCall (.lit .unit))).bind
      checkWrittenOutputGraph) = some true ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ invalidSelfSource).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem shared_self_call_typability :
    (∃ t, Typing ⟨[],[]⟩ sharedSelfCall t) ∧
    (∃ t, Typing ⟨[],[]⟩ (.letE sharedSelfCall (.lit .unit)) t) ∧
    (¬ ∃ t, Typing ⟨[],[]⟩ invalidSelfSource t) := by
  obtain ⟨really,unused,bad⟩ := shared_self_call_decided
  exact ⟨(TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ really).mp rfl,(TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ unused).mp rfl,
    fun typed => Bool.false_ne_true ((TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ bad).mpr typed)⟩

/-- Two independent return users, two supplies at the caller, and two
supplies at the common formal. Changing either pressure is observable. -/
private def openJointPressure (badInput badReturn : Bool) : Scheme :=
  ⟨5,
    [ .accepts (.arrow .int (.param 2)) (.param 0)
    , .accepts (.arrow .int .bool) (.param 0)
    , .accepts (if badInput then .bool else .int) (.param 1)
    , .accepts .never (.param 1)
    , .subtype .bool (.param 2)
    , .subtype (.param 0) (.arrow (.param 1) (.param 3))
    , .subtype (.param 0) (.arrow (.param 1) (.param 4))
    , .accepts (.param 3) .bool
    , .accepts (.param 4) (if badReturn then .int else .bool)
    ],.unit⟩

theorem shared_open_call_transmits_both_pressures :
    checkWrittenOutputGraph (openJointPressure false false) = some true ∧
    checkWrittenOutputGraph (openJointPressure true false) = some false ∧
    checkWrittenOutputGraph (openJointPressure false true) = some false := by
  decide +kernel

#print axioms shared_self_call_decided
#print axioms shared_self_call_typability
#print axioms shared_open_call_transmits_both_pressures

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

private def requireBoolCtx : Env := ⟨[⟨0,.arrow .bool .unit⟩],[]⟩
private def cyclicBoolResult : Expr := .app (.var 0) sharedSelfCall
private def cyclicIntArgument : Expr := .app sharedSelfCall (.lit (.int 1))
private def cyclicField : Expr := .field sharedSelfCall 7

/-- Whole emitter controls: a real pressure asking for Int, a Bool
result, or a record observation cannot pass through this cyclic result. -/
theorem cyclic_result_bad_observations_decided :
    ((SharedSourceChecksC711.raw requireBoolCtx cyclicBoolResult).bind checkWrittenOutputGraph) = some false ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ cyclicIntArgument).bind checkWrittenOutputGraph) = some false ∧
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ cyclicField).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem cyclic_result_bad_observations_not_typable :
    (¬ ∃ t, Typing requireBoolCtx cyclicBoolResult t) ∧
    (¬ ∃ t, Typing ⟨[],[]⟩ cyclicIntArgument t) ∧
    (¬ ∃ t, Typing ⟨[],[]⟩ cyclicField t) := by
  obtain ⟨b,app,proj⟩ := cyclic_result_bad_observations_decided
  exact ⟨fun would => Bool.false_ne_true ((TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ b).mpr would),
    fun would => Bool.false_ne_true ((TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ app).mpr would),
    fun would => Bool.false_ne_true ((TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _ proj).mpr would)⟩

#print axioms cyclic_result_bad_observations_decided
#print axioms cyclic_result_bad_observations_not_typable

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

private def higherSelfCall : Expr := .app sharedSelfCall openIdentity

/-- The second identity is open in the original packet. It is not
replaced by a selected ground argument before the decision. -/
theorem open_higher_self_raw_decided :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ higherSelfCall).bind checkWrittenOutputGraph) = some true := by
  decide +kernel

theorem open_higher_self_raw_support :
    ∃ s, SharedSourceChecksC711.raw ⟨[],[]⟩ higherSelfCall = some s ∧
      (∃ T, s.Instance T) ∧
      (∀ T, Typing ⟨[],[]⟩ higherSelfCall T ↔ ∃ U, s.Instance U ∧ Subtype U T) := by
  have yes := open_higher_self_raw_decided
  cases raw : SharedSourceChecksC711.raw ⟨[],[]⟩ higherSelfCall with
  | none => simp [raw] at yes
  | some s =>
    have read : checkWrittenOutputGraph s = some true := by simpa [raw] using yes
    exact ⟨s,rfl,(check_written_output_graph_exact _ _ read).mp rfl,
      TwoSymbolicHopsFrontier.original_raw_scheme_covers_exactly _ _ _ raw⟩

#print axioms open_higher_self_raw_decided
#print axioms open_higher_self_raw_support

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

private def intAfterHigherSelf : Expr := .app higherSelfCall (.lit (.int 1))

/-- A subsequent integer use cannot satisfy the recursive return
pressure reached through the rigid bottom-formal comparison. -/
theorem open_higher_self_then_int_decided :
    ((SharedSourceChecksC711.raw ⟨[],[]⟩ intAfterHigherSelf).bind checkWrittenOutputGraph) = some false := by
  decide +kernel

theorem open_higher_self_then_int_untypable : ¬ ∃ t, Typing ⟨[],[]⟩ intAfterHigherSelf t := by
  intro would
  exact Bool.false_ne_true ((TwoSymbolicHopsFrontier.actual_raw_decision_exact _ _ _
    open_higher_self_then_int_decided).mpr would)

#print axioms open_higher_self_then_int_decided
#print axioms open_higher_self_then_int_untypable

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

/-- The producer packet itself, not an extracted model, is returned by the
actual lexical route when the common solver has a positive answer. -/
theorem common_returns_original_lexical_packet (env : Env) (e : Expr) (s : Scheme)
    (generated : Lexical.generate env e = some s)
    (found : checkWrittenOutputGraph s = some true) :
    LexicalWitness.run env e = some s := by
  have accepted := (LexicalWitness.decided_common s true found).2
  simp [LexicalWitness.run,generated,accepted]

/-- On an emitted, decidable packet, completeness is a consequence of
generation coverage, not an assumption of a successful witness. -/
theorem common_generated_typing_iff (env : Env) (e : Expr) (s : Scheme) (answer : Bool)
    (generated : Lexical.generate env e = some s)
    (found : checkWrittenOutputGraph s = some answer) :
    answer = true ↔ ∃ t, Typing env e t := by
  rw [check_written_output_graph_exact s answer found]
  exact ⟨fun ⟨t,h⟩ => ⟨t,Lexical.generated_sound env e s generated t h⟩, fun ⟨t,h⟩ => by
    obtain ⟨u,member,_⟩ := LexicalCoverage.lexical_packet_covers env e s t generated h
    exact ⟨u,member⟩⟩

/-- If the fast path misses, a positive decision retains the original
emitted scheme. A fallback never sees the normalized decision packet. -/
theorem common_public_returns_original_packet (env : Env) (e : Expr) (s : Scheme)
    (fastMiss : Impl.inferFast env e = .error .untypable)
    (generated : Lexical.generate env e = some s)
    (found : checkWrittenOutputGraph s = some true) :
    Impl.infer env e = .ok s := by
  have lexical := common_returns_original_lexical_packet env e s generated found
  have chosen := AliasRoutes.certifiedLexical_retains_original env e s lexical
  exact Impl.keepBase _ _ _ (by simp only [Impl.inferBase,fastMiss,chosen])

/-- For every source with an emitted packet and a definitive common
decision, actual public inference succeeds exactly when the source
is declaratively typable. The preexisting fast path may return first. -/
theorem common_public_decision_exact (env : Env) (e : Expr) (s : Scheme) (answer : Bool)
    (generated : Lexical.generate env e = some s)
    (found : checkWrittenOutputGraph s = some answer) :
    (∃ actual, Impl.infer env e = .ok actual) ↔ ∃ t, Typing env e t := by
  constructor
  · rintro ⟨actual,returned⟩
    obtain ⟨⟨t,member⟩,all⟩ := Impl.implemented_returns_are_sound env e actual returned
    exact ⟨t,all t member⟩
  · intro typed
    have yes := (common_generated_typing_iff env e s answer generated found).mpr typed
    subst answer
    cases before : Impl.inferFast env e with
    | ok previous => exact ⟨previous,Impl.keepBase _ _ _ (by simp only [Impl.inferBase,before])⟩
    | error why =>
      cases why
      exact ⟨s,common_public_returns_original_packet env e s before generated found⟩

#print axioms LexicalWitness.decided_common
#print axioms LexicalWitness.legacy_acceptance_preserved
#print axioms common_generated_typing_iff
#print axioms common_public_returns_original_packet
#print axioms common_public_decision_exact

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.GraphRuntimeC712

open ConstraintLanguage

/-- Soundness is already unconditional. The remaining obligation of the
fixed main theorem is existence of a result for every declarative typing:
once a result exists, its principal coverage is already proved. This
lemma is independent of the proof hole in `Main.lean`. -/
theorem public_correct_iff_complete :
    (Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer) ↔ Complete Impl.infer := by
  constructor
  · exact fun complete => complete.2.1
  · intro complete
    refine ⟨Impl.implemented_returns_are_sound,complete,?_⟩
    intro env e t typed
    obtain ⟨s,returned⟩ := complete env e t typed
    obtain ⟨u,member,below⟩ := ApplyPrincipal.returned_is_principal env e s returned t typed
    exact ⟨s,u,returned,member,below⟩

#print axioms public_correct_iff_complete

end Yulang.Goal.GraphRuntimeC712

namespace Yulang.Goal.CyclicArgumentChecks

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open ConstraintLanguage

private def env : Env := ⟨[],[]⟩
private def identity : Expr := .lam (.var 0)
private def selfCall : Expr := .lam (.app (.var 0) (.var 0))
private def repeated : Expr := .app (.app (.app selfCall identity) identity) identity

private abbrev P (i : Fin 13) : Ty (Fin 13) .producer := .param i
private abbrev D (i : Fin 13) : Ty (Fin 13) .demand := .param i
private abbrev I (i : Fin 13) : Ty (Fin 13) .producer := .arrow (D i) (P i)

private def written : Scheme :=
  ⟨13,[
    .subtype (P 3) (.arrow (D 0) (P 1)),
    .subtype (P 5) (.arrow (D 2) (P 3)),
    .subtype (.arrow (.inter (D 6) (D 8)) (P 7)) (.arrow (D 4) (P 5)),
    .subtype (P 8) (.arrow (D 6) (P 7)),
    .accepts (I 10) (D 4),
    .accepts (I 11) (D 2),
    .accepts (I 12) (D 0)], P 1⟩

private theorem exactly_written : Lexical.generate env repeated = some written := rfl

private abbrev pv (a : Assignment 13) (i : Fin 13) : MonoTy := a .producer i
private abbrev dv (a : Assignment 13) (i : Fin 13) : Demand := a .demand i
private abbrev av (a : Assignment 13) (i : Fin 13) : MonoTy := .arrow (dv a i) (pv a i)

/-- No finite assignment to the *actual* emitted piece can satisfy the
two returned callable requirements. This is independent of witness search. -/
private theorem no_written_instance (t : MonoTy) : ¬ written.Instance t := by
  rintro ⟨a,coherent,rows,_⟩
  have co : Intro.Compatible (a : Assignment 13) := coherent
  have h (r : Bound (Fin 13)) (mem : r ∈ written.bounds) : Apply.Holds a r := by
    cases r <;> exact rows _ mem
  have b₀ : Subtype (pv a 3) (.arrow (dv a 0) (pv a 1)) :=
    h (.subtype (P 3) (.arrow (D 0) (P 1))) (List.mem_cons_self)
  have b₁ : Subtype (pv a 5) (.arrow (dv a 2) (pv a 3)) :=
    h (.subtype (P 5) (.arrow (D 2) (P 3))) (List.mem_cons_of_mem _ (List.mem_cons_self))
  have b₂ : Subtype (.arrow (.inter (dv a 6) (dv a 8)) (pv a 7)) (.arrow (dv a 4) (pv a 5)) :=
    h (.subtype (.arrow (.inter (D 6) (D 8)) (P 7)) (.arrow (D 4) (P 5))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  have b₃ : Subtype (pv a 8) (.arrow (dv a 6) (pv a 7)) :=
    h (.subtype (P 8) (.arrow (D 6) (P 7))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  have i₁ : Accepts CastTable.empty (av a 10) (dv a 4) :=
    h (.accepts (I 10) (D 4)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  have i₂ : Accepts CastTable.empty (av a 11) (dv a 2) :=
    h (.accepts (I 11) (D 2)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  have i₃ : Accepts CastTable.empty (av a 12) (dv a 0) :=
    h (.accepts (I 12) (D 0)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
  have ⟨admitted₆,admitted₈⟩ := (Order.accepts_inter_iff _ _ _ _).mp
    (FunctionOrder.sub_arrow_accepts_argument b₂ i₁)
  have follows₈ k (q : Probe)
      (seen : q.holdsAt CastTable.empty k (.arrow (dv a 6) (pv a 7) : MonoTy)) :
      q.holdsAt CastTable.empty k (av a 10) :=
    admitted₈ k q (co (8 : Fin 13) CastTable.empty k q (subtype_keeps_empty_observations b₃ k q seen))
  have ⟨cyclic₁,from7⟩ := self_offer_through_upper_arrow (pv a 10) (pv a 7) (dv a 10) (dv a 6)
    follows₈ admitted₆
  let last : Demand := .arrow (av a 12) .any
  let nested : Demand := .arrow (av a 11) last
  have for3 : Accepts CastTable.empty (pv a 3) last :=
    b₀ CastTable.empty _ (FunctionOrder.arrow_accepts_intro _ _ _ _ _ i₃ (FunctionOrder.acceptsAny _ _))
  have at5 : Accepts CastTable.empty (pv a 5) (.arrow (av a 11) .any) :=
    b₁ CastTable.empty _ (FunctionOrder.arrow_accepts_intro _ _ _ _ _ i₂ (FunctionOrder.acceptsAny _ _))
  have for5 : Accepts CastTable.empty (pv a 5) nested :=
    call_along_subtyped_result _ _ _ _ _ _ b₁ at5 for3
  have lower7 := FunctionOrder.sub_arrow_result b₂
  have for10 : Accepts CastTable.empty (pv a 10) nested := fun k q obs =>
    from7 k q (subtype_keeps_empty_observations lower7 k q (for5 k q obs))
  exact recursive_return_argument_conflict (pv a 10) (pv a 12) (av a 11) (dv a 10) (dv a 12)
    (co (10 : Fin 13)) (co (12 : Fin 13)) cyclic₁ for10

theorem repeated_identity_has_no_type : ¬ ∃ t, Typing env repeated t := by
  rintro ⟨t,typed⟩
  obtain ⟨u,model,_⟩ := LexicalCoverage.lexical_packet_covers env repeated written t exactly_written typed
  exact no_written_instance u model

theorem repeated_identity_is_rejected : Impl.infer env repeated = .error .untypable := by
  cases ran : Impl.infer env repeated with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨⟨t,mem⟩,sound⟩ := Impl.implemented_returns_are_sound env repeated s ran
    exact False.elim (repeated_identity_has_no_type ⟨t,sound t mem⟩)

-- Keep the constraint-level decision regression separate from the proof above:
-- a runtime change must not silently turn the certified negative into unknown.
#guard ((Lexical.generate env repeated).bind checkWrittenOutputGraph) == some false
#guard !(Impl.infer env repeated).isOk

#print axioms repeated_identity_has_no_type
#print axioms repeated_identity_is_rejected

end Yulang.Goal.CyclicArgumentChecks


namespace Yulang.Goal.TwoBinderModelBoundary
abbrev Ann := AnnotationTy Empty
def fits (x y : Ann) : Prop := Accepts CastTable.empty (x.toTy .producer) (y.toTy .demand)
theorem self (x : Ann) : fits x x := by
  intro depth probe h
  exact (AnnotationViews.holds_eq CastTable.empty depth x probe).mp h
theorem top (x : Ann) : fits x .any := FunctionOrder.acceptsAny _ _
theorem arrow {x₁ x₂ y₁ y₂ : Ann} (contra : fits y₁ x₁) (co : fits x₂ y₂) :
    fits (.arrow x₁ x₂) (.arrow y₁ y₂) :=
  FunctionOrder.arrow_accepts_intro _ _ _ _ _ contra co

structure LoopModel (c : Ann) where
  z : Ann
  b : Ann
  p : Ann
  a : Ann
  zExact : z = .arrow c .any
  bExact : b = .arrow z z
  pExact : p = .arrow b z
  aExact : a = .arrow p p
  aFits : fits a p

theorem solve_from_two_comparisons
    (c : Ann)
    (fitsZ : fits c (.arrow c .any))
    (fitsB : fits c (.arrow (.arrow c .any) (.arrow c .any))) :
    Nonempty (LoopModel c) := by
  let z : Ann := .arrow c .any
  let b : Ann := .arrow z z
  let p : Ann := .arrow b z
  let a : Ann := .arrow p p
  have bz : fits b z := arrow fitsZ (top z)
  have pz : fits p z := arrow fitsB (top z)
  have bp : fits b p := arrow bz (self z)
  exact ⟨⟨z,b,p,a,rfl,rfl,rfl,rfl,arrow bp pz⟩⟩

theorem two_unrestricted_binders_solve (r : Ann) : Nonempty (LoopModel (.arrow .any (.arrow .any r))) := by
  let c : Ann := .arrow .any (.arrow .any r)
  let z : Ann := .arrow c .any
  have cz : fits c z := arrow (top c) (top _)
  have cb : fits c (.arrow z z) := arrow (top z) (arrow (top c) (top r))
  exact solve_from_two_comparisons c cz cb

#print axioms solve_from_two_comparisons
#print axioms two_unrestricted_binders_solve

def idTerm : Expr := .lam (.var 0)
def selfTerm : Expr := .lam (.app (.var 0) (.var 0))
def threeCalls (arg : Expr) : Expr := .app (.app (.app selfTerm idTerm) idTerm) arg

private theorem id_typed (env : Env) (x : Ann) :
    Typing env idTerm ((AnnotationTy.arrow x x).toTy .producer) := by
  apply LocalTyping.lam
  refine LocalTyping.var rfl (BindingTyping.parameter ?_)
  intro casts depth probe h
  exact (AnnotationViews.holds_eq casts depth x probe).mpr h

theorem good_final_argument (env : Env) (e : Expr) (c : Ann)
    (m : LoopModel c) (typed : Typing env e (c.toTy .producer)) :
    Typing env (threeCalls e) .any := by
  let shared : Demand := .inter (m.p.toTy .demand) (m.a.toTy .demand)
  let ctx := env.locals.map Binding.signature
  have seeFn : LocalTyping env.enums (.parameter shared :: ctx) (.var 0) (m.a.toTy .producer) := by
    refine LocalTyping.var rfl (BindingTyping.parameter ?_)
    intro casts depth probe h
    exact (Order.demand_inter_probes casts _ _ depth probe).mpr
      (Or.inr ((AnnotationViews.holds_eq casts depth m.a probe).mpr h))
  have seeArg : LocalTyping env.enums (.parameter shared :: ctx) (.var 0) (m.p.toTy .demand) := by
    refine LocalTyping.var rfl (BindingTyping.parameter ?_)
    intro casts depth probe h
    exact (Order.demand_inter_probes casts _ _ depth probe).mpr (Or.inl h)
  have asFn : LocalTyping env.enums (.parameter shared :: ctx) (.var 0)
      (Ty.arrow (p := .producer) (m.p.toTy .demand) (m.p.toTy .producer)) := by
    change LocalTyping env.enums (.parameter shared :: ctx) (.var 0) ((AnnotationTy.arrow m.p m.p).toTy .producer)
    rw [← m.aExact]
    exact seeFn
  have source : Typing env selfTerm (.arrow shared (m.p.toTy .producer)) :=
    LocalTyping.lam (LocalTyping.app asFn seeArg)
  have firstId : Typing env idTerm (m.a.toTy .producer) := by rw [m.aExact]; exact id_typed env m.p
  have secondId : Typing env idTerm (m.b.toTy .producer) := by rw [m.bExact]; exact id_typed env m.z
  have both : Accepts CastTable.empty (m.a.toTy .producer) shared :=
    (Order.accepts_inter_iff _ _ _ _).mpr ⟨m.aFits,self m.a⟩
  have first : Typing env (.app selfTerm idTerm) (m.p.toTy .producer) :=
    LocalTyping.app source (LocalTyping.check firstId both)
  have firstCall : Typing env (.app selfTerm idTerm) (.arrow (m.b.toTy .demand) (m.z.toTy .producer)) := by
    change Typing env (.app selfTerm idTerm) ((AnnotationTy.arrow m.b m.z).toTy .producer)
    rw [← m.pExact]
    exact first
  have second : Typing env (.app (.app selfTerm idTerm) idTerm) (m.z.toTy .producer) :=
    LocalTyping.app firstCall (LocalTyping.check secondId (self m.b))
  have secondCall : Typing env (.app (.app selfTerm idTerm) idTerm) (.arrow (c.toTy .demand) .any) := by
    change Typing env (.app (.app selfTerm idTerm) idTerm) ((AnnotationTy.arrow c .any).toTy .producer)
    rw [← m.zExact]
    exact second
  exact LocalTyping.app secondCall (LocalTyping.check typed (self c))

/-- An arbitrary term with two unrestricted inputs, not only a lambda
with a particular syntax, can be the last argument. -/
theorem any_rank_two_argument (env : Env) (e : Expr) (r : Ann)
    (typed : Typing env e ((AnnotationTy.arrow .any (.arrow .any r)).toTy .producer)) :
    Typing env (threeCalls e) .any := by
  obtain ⟨m⟩ := two_unrestricted_binders_solve r
  exact good_final_argument _ _ _ m typed

#print axioms good_final_argument
#print axioms any_rank_two_argument

private def env : Env := ⟨[],[]⟩

inductive Body where
  | unit
  | inner
  | outer

def withTwoBinders : Body → Expr
  | .unit => .lam (.lam (.lit .unit))
  | .inner => .lam (.lam (.var 0))
  | .outer => .lam (.lam (.var 1))

def testTerm (body : Body) : Expr := threeCalls (withTwoBinders body)

private def tailShape : Body → Ann
  | .unit => .unit
  | .inner | .outer => .any

private theorem two_binder_value_typed (b : Body) :
    Typing env (withTwoBinders b) ((AnnotationTy.arrow .any (.arrow .any (tailShape b))).toTy .producer) := by
  have anyParam := fun c k p => (AnnotationViews.holds_eq c k .any p).mpr
  cases b
  · exact LocalTyping.lam (LocalTyping.lam LocalTyping.lit)
  · exact LocalTyping.lam (LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter anyParam)))
  · exact LocalTyping.lam (LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter anyParam)))

/-- The positive source controls remain positive independently of the
reader and of proof-by-evaluation over possible assignments. -/
theorem two_binders_have_a_type (b : Body) : ∃ t, Typing env (testTerm b) t :=
  ⟨.any,any_rank_two_argument _ _ _ (two_binder_value_typed b)⟩

/-- Each actual generator packet for the positive controls has a
finite model as a consequence of declarative typing, without asking
the executable reader whether it recognizes the open argument. -/
theorem two_binder_packet_has_model (b : Body) :
    ∃ s t, Lexical.generate env (testTerm b) = some s ∧ s.Instance t := by
  let s : Scheme := (Lexical.generate env (testTerm b)).getD ⟨0,[],.never⟩
  have actual : Lexical.generate env (testTerm b) = some s := by cases b <;> rfl
  obtain ⟨t,typed⟩ := two_binders_have_a_type b
  obtain ⟨u,model,_⟩ := LexicalCoverage.lexical_packet_covers env (testTerm b) s t actual typed
  exact ⟨s,u,actual,model⟩

open ConstraintLanguage in
#guard ((Lexical.generate env (testTerm .unit)).bind checkWrittenOutputGraph) == some true

open ConstraintLanguage

private def innerPacket : Scheme := (Lexical.generate env (testTerm .inner)).getD ⟨0,[],.never⟩

private theorem inner_emits : Lexical.generate env (testTerm .inner) = some innerPacket := rfl

-- This finite decision is reduced in the kernel, not just observed at runtime.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3600000 in
theorem inner_common_decides :
    checkWrittenOutputGraph innerPacket = some true := by decide +kernel

theorem inner_returns_original_packet :
    ∃ s, Lexical.generate env (testTerm .inner) = some s ∧ Impl.infer env (testTerm .inner) = .ok s :=
  ⟨innerPacket,inner_emits,
    GraphRuntimeC712.common_public_returns_original_packet _ _ _ rfl inner_emits inner_common_decides⟩

theorem inner_result_principal (t : MonoTy) (typed : Typing env (testTerm .inner) t) :
    ∃ s u, Impl.infer env (testTerm .inner) = .ok s ∧ s.Instance u ∧ Subtype u t := by
  obtain ⟨s,_,returned⟩ := inner_returns_original_packet
  obtain ⟨u,member,below⟩ := ApplyPrincipal.returned_is_principal _ _ _ returned _ typed
  exact ⟨s,u,returned,member,below⟩

#guard ((Lexical.generate env (testTerm .inner)).bind checkWrittenOutputGraph) == some true
#guard (Impl.infer env (testTerm .inner)).isOk
#print axioms inner_common_decides
#print axioms inner_returns_original_packet
#print axioms inner_result_principal
#print axioms two_binders_have_a_type
#print axioms two_binder_packet_has_model
end Yulang.Goal.TwoBinderModelBoundary


namespace Yulang.Goal.RelayBoundaryControls

open ConstraintLanguage ConstraintLanguage.RelayCluster SubtypeWitness

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

private def graphExample : Cluster 2 :=
  ⟨fun i => if i.val = 0 then [1] else [],
   fun i => if i.val = 1 then 1 else 0⟩

theorem outer_graph_is_decided_directly : (solveCluster graphExample).isSome = true := by
  decide +kernel

private def selected : Fin 2 → Pair := (solveCluster graphExample).getD (fun _ => ⟨.any,.any⟩)
private def C : AnnotationTy Empty := .arrow .any (.arrow .any .any)
private def Z : AnnotationTy Empty := .arrow C .any
private def B : AnnotationTy Empty := .arrow Z Z
private def P : AnnotationTy Empty := .arrow B Z
private def A : AnnotationTy Empty := .arrow P P

private def env : Env := ⟨[],[]⟩
private def term : Expr := TwoBinderModelBoundary.testTerm .outer
private def written : Scheme := (Lexical.generate env term).getD ⟨0,[],.never⟩
private theorem actually_emits : Lexical.generate env term = some written := rfl

private def chooseStatic (i : Nat) : AnnotationTy Empty :=
  match i with
  | 0 => C
  | 2 => B
  | 3 | 11 => Z
  | 5 | 6 | 7 | 10 => P
  | 8 => A
  | _ => .any

private def selectTy (p : Polarity) (i : Fin 2) : Ty Empty p :=
  match p with | .producer => (selected i).producer | .demand => (selected i).demand

private theorem select_first :
    ∀ p, selectTy p 0 = Z.toTy p := by
  intro p
  cases p <;> decide +kernel

private theorem select_second :
    ∀ p, selectTy p 1 = (.any : AnnotationTy Empty).toTy p := by
  intro p
  cases p <;> decide +kernel

private def whole (p : Polarity) (i : Fin written.parameters) : Ty Empty p :=
  if i.val = 4 then
    match p with
    | .producer => .any
    | .demand => .inter (P.toTy .demand) (A.toTy .demand)
  else if i.val = 11 then selectTy p 0
    else if i.val = 12 then selectTy p 1
      else (chooseStatic i.val).toTy p

private theorem whole_non_special (p : Polarity) (i : Fin written.parameters) (different : i.val ≠ 4) :
    whole p i = (chooseStatic i.val).toTy p := by
  rw [whole.eq_def,ite_eq_right different]
  by_cases first : i.val = 11
  · simp [first,select_first,chooseStatic]
  · by_cases second : i.val = 12
    · simp [second,select_second,chooseStatic]
    · simp [first,second]

private theorem whole_coherent : Intro.Compatible whole := by
  intro i c k q want
  by_cases bound : i.val = 4
  · simp only [whole,bound,ite_true] at want ⊢
    cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  · rw [whole_non_special _ _ bound] at want ⊢
    exact (AnnotationViews.holds_eq c k (chooseStatic i.val) q).mpr want

/-- The relay decision has been extended to a concrete witness of the
original emitted rows, not only a positive Boolean on an abstract graph.
The public inference pipeline is not altered by this independent test. -/
theorem graph_solution_extends_to_the_actual_source_packet :
    ∃ t, written.Instance t := by
  have okay : LexicalWitness.verifies written whole = true := by decide +kernel
  exact ⟨_,LexicalWitness.checked_instance written whole whole_coherent okay⟩

theorem graph_constructs_a_model_for_the_emitted_outer_projection :
    ∃ s t, Lexical.generate env term = some s ∧ s.Instance t := by
  obtain ⟨t,model⟩ := graph_solution_extends_to_the_actual_source_packet
  exact ⟨written,t,actually_emits,model⟩

#print axioms outer_graph_is_decided_directly
#print axioms graph_constructs_a_model_for_the_emitted_outer_projection

end Yulang.Goal.RelayBoundaryControls
