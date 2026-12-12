import Goal.ChecksC705
import Goal.SharedSourceChecksC711
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CallableReplayChecksC710

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

abbrev callback : AnnotationTy (Fin 0) := .arrow .any .bool
abbrev onInt : Signature := ⟨0,.arrow (.arrow .int .bool) .unit⟩
abbrev onUnit : Signature := ⟨0,.arrow (.arrow .unit .bool) .int⟩
def env : Env := ⟨[onInt,onUnit],[]⟩

def idSyntax : Expr := .lam (.var 0)
def source : Expr := .app idSyntax (.lam (.lit (.bool true)))
def body (first second : Nat) : Expr :=
  .record [(0,.app (.var first) (.var 0)),(1,.app (.var second) (.var 0))]
def bare : Expr := .letE source (body 1 2)
def wrapped : Expr := .lam (.letE source (body 2 3))

abbrev cb : MonoTy := .arrow .any .bool
abbrev out : MonoTy := .record (.cons 0 .unit (.cons 1 .int .nil))

private theorem same_callback_observations (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (cb : MonoTy) ↔ q.holdsAt c k (.arrow .any .bool : Demand) := by
  exact (AnnotationViews.holds_eq c k (.arrow .any .bool) q).symm

private theorem stored_callback (ctx : List Binding) : LocalTyping env.enums ctx source cb := by
  apply LocalTyping.app (input := .arrow .any .bool)
  · exact LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
      (fun c k q h => (same_callback_observations c k q).mp h)))
  · apply LocalTyping.check (LocalTyping.lam (LocalTyping.lit (value := .bool true)))
    exact fun k q h => (same_callback_observations CastTable.empty k q).mpr h

private theorem two_consumers (ctx : List Binding) (i j : Nat)
    (slot : ctx[0]? = some (.mono cb))
    (first : ctx[i]? = some (.signature onInt))
    (second : ctx[j]? = some (.signature onUnit)) :
    LocalTyping env.enums ctx (body i j) out := by
  have goodInt : LocalTyping env.enums ctx (.var i) (.arrow (.arrow .int .bool) .unit) :=
    LocalTyping.var first (BindingTyping.signature (ComputedLet.signature_instance _))
  have goodUnit : LocalTyping env.enums ctx (.var j) (.arrow (.arrow .unit .bool) .int) :=
    LocalTyping.var second (BindingTyping.signature (ComputedLet.signature_instance _))
  have chosen := LocalTyping.var (enums := env.enums) slot BindingTyping.mono
  exact LocalTyping.record (.cons
    (LocalTyping.app goodInt (LocalTyping.check chosen ((GroundCheck.accepts_iff _ _).mp rfl)))
    (.cons (LocalTyping.app goodUnit (LocalTyping.check chosen ((GroundCheck.accepts_iff _ _).mp rfl))) .nil))

theorem bare_is_well_typed : Typing env bare out :=
  LocalTyping.letMono (stored_callback _) (two_consumers _ 1 2 rfl rfl rfl)

theorem wrapped_is_well_typed : Typing env wrapped (.arrow .any out) :=
  LocalTyping.lam (LocalTyping.letMono (stored_callback _) (two_consumers _ 2 3 rfl rfl rfl))

def succeeds (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | _ => false

theorem wrapped_returns_its_principal_scheme :
    ∃ s, Impl.infer env wrapped = .ok s ∧
      ∀ t, Typing env wrapped t → ∃ u, s.Instance u ∧ Subtype u t := by
  have found : ∃ s, Impl.infer env wrapped = .ok s := by
    exact Impl.complete_infer _ _ _ wrapped_is_well_typed
  obtain ⟨s,seen⟩ := found
  exact ⟨s,seen,ApplyPrincipal.returned_is_principal _ _ _ seen⟩

abbrev identityScheme : Scheme := ⟨1,[],.arrow (.param 0) (.param 0)⟩
abbrev callbackScheme : Scheme := ⟨1,[],.arrow (.param 0) .bool⟩
abbrev sourceScheme : Scheme := Apply.packet identityScheme callbackScheme (.param 0) (.param 0)

theorem source_fast_path_keeps_the_call_argument_bound : Impl.infer env source = .ok sourceScheme := by
  decide +kernel

theorem bare_returns_its_principal_scheme :
    ∃ s, Impl.infer env bare = .ok s ∧
      ∀ t, Typing env bare t → ∃ u, s.Instance u ∧ Subtype u t := by
  have accepted : ∃ s, Impl.infer env bare = .ok s := by
    exact Impl.complete_infer _ _ _ bare_is_well_typed
  obtain ⟨s,found⟩ := accepted
  exact ⟨s,found,ApplyPrincipal.returned_is_principal _ _ _ found⟩

-- Keep the source-produced shape both in one whole lexical packet and
-- in the separate packets built by the public computed-let route.
#guard (MixedMono.runLexical env bare).isSome
#guard succeeds wrapped
#guard succeeds bare

#print axioms bare_is_well_typed
#print axioms wrapped_is_well_typed
#print axioms wrapped_returns_its_principal_scheme
#print axioms source_fast_path_keeps_the_call_argument_bound
#print axioms bare_returns_its_principal_scheme
end Yulang.Goal.CallableReplayChecksC710

namespace Yulang.Goal.ReturnedFunctionFrontierC723
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId := Expr.lam (.lam (.record [(7,.var 1),(8,.var 0)]))
private abbrev constInt := Expr.lam (.lam (.record [(7,.lit (.int 1)),(8,.lit (.bool true))]))
private abbrev callTwice := Expr.app (.app (.var 0) (.lit (.int 0))) (.lit (.bool true))
private abbrev observe := Expr.lam (.field callTwice 8)
private abbrev payload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 7 .int (.cons 8 .bool .nil))
private abbrev requiredRecord : Demand := .record (.cons 7 .int (.cons 8 .bool .nil))
private abbrev sigma : MonoTy := .arrow .int (.arrow .bool valueRecord)
private abbrev delta : Demand := .arrow .int (.arrow .bool requiredRecord)
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .bool) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .bool) .nil))))

theorem a_second_call_does_not_reuse_the_first_argument :
    Typing env source (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: env.locals.map Binding.signature
  have inst : Signature.Instance contract (.arrow requested .unit) := by
    let a (p : Polarity) (_ : Fin 1) : Ty Empty p :=
      match p with | .producer => sigma | .demand => delta
    refine ⟨a,fun _ => PolarView.demandView_guarantees sigma,?_,rfl⟩
    intro b empty
    exact False.elim (List.not_mem_nil empty)
  have f : LocalTyping [] ctx (.var 1) (.arrow requested .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature inst)
  have chosen : LocalTyping [] ctx select (.arrow requested .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have readOuter : LocalTyping [] (.parameter .bool :: .parameter .int :: ctx) (.var 1) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have readInner : LocalTyping [] (.parameter .bool :: .parameter .int :: ctx) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons readOuter (FieldsTyping.cons readInner FieldsTyping.nil))))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.lam (LocalTyping.record (FieldsTyping.cons LocalTyping.lit
      (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil))))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have calledOnce : LocalTyping [] (.parameter delta::ctx)
      (.app (.var 0) (.lit (.int 0))) (.arrow .bool valueRecord : MonoTy) :=
    LocalTyping.app target (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .int .int).mp rfl))
  have called : LocalTyping [] (.parameter delta::ctx) callTwice valueRecord :=
    LocalTyping.app calledOnce (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .bool .bool).mp rfl))
  have observedRow : LocalTyping [] (.parameter delta::ctx)
      callTwice (.record (.cons 8 .bool .nil) : MonoTy) :=
    LocalTyping.subsume called (RecordOrder.singletonProjection _ 8 .bool rfl)
  have obs : LocalTyping [] ctx observe (.arrow delta .bool : MonoTy) :=
    LocalTyping.lam (LocalTyping.field observedRow)
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))


private abbrev intContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev intEnv : Env := ⟨[intContract],[]⟩
private abbrev firstObserver := Expr.lam (.field callTwice 7)
private abbrev firstPayload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,firstObserver)]
private abbrev wrongPeer :=
  Expr.lam (.lam (.record [(7,.lit (.int 1)),(8,.lit (.int 1))]))
private abbrev wrongPayload := Expr.record [(0,wrapId),(1,wrongPeer),(2,idExpr),(3,observe)]

private abbrev PrincipalReturn (env : Env) (source : Expr) :=
  ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
    (∀ u,s.Instance u → Typing env source u) ∧
    ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t

private theorem decided_true (e : Env) (body : Expr)
    (decision : (SharedSourceChecksC711.raw e (.lam body)).bind GraphNormalize.decision = some true) :
    PrincipalReturn e (.lam body) := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer e body decision
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem second_call_returns_the_bool_field_principally : PrincipalReturn env source := by
  apply decided_true
  set_option cbv.maxSteps 1800000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem first_argument_reaches_its_own_field_across_two_calls :
    PrincipalReturn intEnv (.lam (.app select firstPayload)) := by
  apply decided_true
  set_option cbv.maxSteps 1800000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem contradicting_the_second_call_has_no_source_type :
    ¬ ∃ t, Typing intEnv (.lam (.app select wrongPayload)) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1800000 in cbv

#print axioms a_second_call_does_not_reuse_the_first_argument
#print axioms second_call_returns_the_bool_field_principally
#print axioms first_argument_reaches_its_own_field_across_two_calls
#print axioms contradicting_the_second_call_has_no_source_type
end Yulang.Goal.ReturnedFunctionFrontierC723

namespace Yulang.Goal.FunctionFieldFrontierC723
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId :=
  Expr.lam (.record [(7,.lam (.record [(4,.var 1),(9,.var 0)]))])
private abbrev constInt :=
  Expr.lam (.record [(7,.lam (.record [(4,.lit (.int 1)),(9,.lit (.bool true))]))])
private abbrev firstCall := Expr.app (.var 0) (.lit (.int 0))
private abbrev callTwice := Expr.app (.field firstCall 7) (.lit (.bool true))
private abbrev observe := Expr.lam (.field callTwice 9)
private abbrev payload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 4 .int (.cons 9 .bool .nil))
private abbrev requiredRecord : Demand := .record (.cons 4 .int (.cons 9 .bool .nil))
private abbrev wrappingValue : MonoTy := .record (.cons 7 (.arrow .bool valueRecord) .nil)
private abbrev sigma : MonoTy := .arrow .int wrappingValue
private abbrev wrappingDemand : Demand := .record (.cons 7 (.arrow .bool requiredRecord) .nil)
private abbrev delta : Demand := .arrow .int wrappingDemand
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .bool) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .bool) .nil))))

theorem function_field_application_has_independent_typing :
    Typing env source (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: env.locals.map Binding.signature
  have inst : Signature.Instance contract (.arrow requested .unit) := by
    let a (p : Polarity) (_ : Fin 1) : Ty Empty p :=
      match p with | .producer => sigma | .demand => delta
    refine ⟨a,fun _ => PolarView.demandView_guarantees sigma,?_,rfl⟩
    intro b empty
    exact False.elim (List.not_mem_nil empty)
  have f : LocalTyping [] ctx (.var 1) (.arrow requested .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature inst)
  have chosen : LocalTyping [] ctx select (.arrow requested .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have readOuter : LocalTyping [] (.parameter .bool :: .parameter .int :: ctx) (.var 1) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have readInner : LocalTyping [] (.parameter .bool :: .parameter .int :: ctx) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons
      (LocalTyping.lam (LocalTyping.record
        (FieldsTyping.cons readOuter (FieldsTyping.cons readInner FieldsTyping.nil)))) FieldsTyping.nil))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons
      (LocalTyping.lam (LocalTyping.record
        (FieldsTyping.cons LocalTyping.lit (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil)))) FieldsTyping.nil))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have calledOnce : LocalTyping [] (.parameter delta::ctx) firstCall wrappingValue :=
    LocalTyping.app target (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .int .int).mp rfl))
  have readFn : LocalTyping [] (.parameter delta::ctx) (.field firstCall 7) (.arrow .bool valueRecord : MonoTy) :=
    LocalTyping.field calledOnce
  have called : LocalTyping [] (.parameter delta::ctx) callTwice valueRecord :=
    LocalTyping.app readFn (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .bool .bool).mp rfl))
  have observedRow : LocalTyping [] (.parameter delta::ctx)
      callTwice (.record (.cons 9 .bool .nil) : MonoTy) :=
    LocalTyping.subsume called (RecordOrder.singletonProjection _ 9 .bool rfl)
  have obs : LocalTyping [] ctx observe (.arrow delta .bool : MonoTy) :=
    LocalTyping.lam (LocalTyping.field observedRow)
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))


private abbrev intContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev intEnv : Env := ⟨[intContract],[]⟩
private abbrev firstObserver := Expr.lam (.field callTwice 4)
private abbrev firstPayload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,firstObserver)]
private abbrev wrongPeer :=
  Expr.lam (.record [(7,.lam (.record [(4,.lit (.int 1)),(9,.lit (.int 1))]))])
private abbrev wrongPayload := Expr.record [(0,wrapId),(1,wrongPeer),(2,idExpr),(3,observe)]

private abbrev PrincipalReturn (env : Env) (source : Expr) :=
  ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
    (∀ u,s.Instance u → Typing env source u) ∧
    ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t

private theorem accepted (e : Env) (body : Expr)
    (decision : (SharedSourceChecksC711.raw e (.lam body)).bind GraphNormalize.decision = some true) :
    PrincipalReturn e (.lam body) := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer e body decision
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem projection_then_application_keeps_the_second_input :
    PrincipalReturn env source := by
  apply accepted
  set_option cbv.maxSteps 2000000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem projection_then_application_keeps_the_captured_input :
    PrincipalReturn intEnv (.lam (.app select firstPayload)) := by
  apply accepted
  set_option cbv.maxSteps 2000000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem projection_then_application_cannot_retype_the_second_input :
    ¬ ∃ t, Typing intEnv (.lam (.app select wrongPayload)) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2000000 in cbv

#print axioms function_field_application_has_independent_typing
#print axioms projection_then_application_keeps_the_second_input
#print axioms projection_then_application_keeps_the_captured_input
#print axioms projection_then_application_cannot_retype_the_second_input

private abbrev reorderedWrap :=
  Expr.lam (.record [(7,.lam (.record [(4,.var 1),(9,.var 0)])),(8,.var 0)])
private abbrev reorderedPeer :=
  Expr.lam (.record [(7,.lam (.record [(4,.lit (.int 1)),(9,.lit (.bool true))])),
    (8,.lit (.int 1))])
private abbrev reorderedPayload := Expr.record [(0,reorderedWrap),(1,reorderedPeer),(2,idExpr),(3,observe)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem lexical_slots_are_preserved_when_nested_demands_interleave :
    PrincipalReturn env (.lam (.app select reorderedPayload)) := by
  apply accepted
  set_option cbv.maxSteps 2200000 in cbv

#print axioms lexical_slots_are_preserved_when_nested_demands_interleave
end Yulang.Goal.FunctionFieldFrontierC723
