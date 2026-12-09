import Goal.GraphRuntimeC712
import Goal.ApplyPrincipal
import Goal.SourceModelDepth
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProjectionReplayChecksC710

open SourceModelDepth

def probeModel (n : Nat) : Bool :=
  match MixedMono.emit (n := MixedMono.bodyWidth root (program n)) root
      (MixedMono.bank root (program n)) [] 0 (program n) with
  | none => false
  | some p => LexicalWitness.checksReplayRecord ⟨_,p.bounds,p.body⟩

def accepted (e : Expr) : Bool :=
  match Impl.infer root e with
  | .ok _ => true
  | .error _ => false

-- Before the replay proposal, these depth-2 through depth-4 cases
-- had finite models but both the bare and lambda-wrapped entries refused.
#guard (List.range' 2 3).all probeModel
#guard (List.range' 2 3).all (fun n => accepted (program n))
#guard (List.range' 2 3).all (fun n => accepted (.lam (program n)))

theorem depth_two_is_typed : Typing root (program 2) .unit := program_typed 2

theorem any_public_depth_two_return_covers (s : Scheme) (result : Impl.infer root (program 2) = .ok s)
    (t : MonoTy) (typed : Typing root (program 2) t) : ∃ u, s.Instance u ∧ Subtype u t :=
  ApplyPrincipal.returned_is_principal _ _ _ result t typed

theorem actual_depth_two_slot_budget {N : Nat} (bank cap : Nat) (p : Lexical.Packet N)
    (actual : MixedMono.emit root bank [] 0 (program 2) = some p) :
    (∃ a : Lexical.Assignment N, Intro.Compatible a ∧ SharedMono.BoundModel a p.bounds ∧
      ∀ mode i, GroundCheck.nodeCount (a mode i) ≤ cap) ↔ 7 ≤ cap :=
  exact_budget bank 2 cap p actual

#print axioms depth_two_is_typed
#print axioms any_public_depth_two_return_covers
#print axioms actual_depth_two_slot_budget
end Yulang.Goal.ProjectionReplayChecksC710

namespace Yulang.Goal.ArgumentRecordSourceC723
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId := Expr.lam (.record [(7,.field (.var 0) 4),(8,.field (.var 0) 9)])
private abbrev constInt := Expr.lam (.record [(7,.lit (.int 1)),(8,.lit (.bool true))])
private abbrev input := Expr.record [(4,.lit (.int 0)),(9,.lit (.bool true))]
private abbrev callTwice := Expr.app (.var 0) input
private abbrev observe := Expr.lam (.field callTwice 8)
private abbrev payload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 7 .int (.cons 8 .bool .nil))
private abbrev requiredRecord : Demand := .record (.cons 7 .int (.cons 8 .bool .nil))
private abbrev inputProducer : MonoTy := .record (.cons 4 .int (.cons 9 .bool .nil))
private abbrev inputDemand : Demand := .record (.cons 4 .int (.cons 9 .bool .nil))
private abbrev sigma : MonoTy := .arrow inputDemand valueRecord
private abbrev delta : Demand := .arrow inputProducer requiredRecord
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .bool) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .bool) .nil))))

theorem different_fields_of_the_record_argument_have_independent_typing :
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
  have whole : LocalTyping [] (.parameter inputDemand :: ctx) (.var 0) inputProducer :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees inputProducer))
  have readFirst : LocalTyping [] (.parameter inputDemand :: ctx) (.field (.var 0) 4) (.int : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume whole (RecordOrder.singletonProjection _ 4 .int rfl))
  have readSecond : LocalTyping [] (.parameter inputDemand :: ctx) (.field (.var 0) 9) (.bool : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume whole (RecordOrder.singletonProjection _ 9 .bool rfl))
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons readFirst (FieldsTyping.cons readSecond FieldsTyping.nil)))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons LocalTyping.lit (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil)))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have actualInput : LocalTyping [] (.parameter delta::ctx) input inputProducer :=
    LocalTyping.record (FieldsTyping.cons LocalTyping.lit (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil))
  have called : LocalTyping [] (.parameter delta::ctx) callTwice valueRecord :=
    LocalTyping.app target (LocalTyping.check actualInput
      ((GroundCheck.accepts_iff inputProducer inputDemand).mp rfl))
  have observedRow : LocalTyping [] (.parameter delta::ctx)
      callTwice (.record (.cons 8 .bool .nil) : MonoTy) :=
    LocalTyping.subsume called (RecordOrder.singletonProjection _ 8 .bool rfl)
  have obs : LocalTyping [] ctx observe (.arrow delta .bool : MonoTy) :=
    LocalTyping.lam (LocalTyping.field observedRow)
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))


private abbrev wrongContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev wrongEnv : Env := ⟨[wrongContract],[]⟩
private abbrev wrongPeer := Expr.lam (.record [(7,.lit (.int 1)),(8,.lit (.int 1))])
private abbrev wrongPayload := Expr.record [(0,wrapId),(1,wrongPeer),(2,idExpr),(3,observe)]
private abbrev ReturnsPrincipal (e : Env) (program : Expr) :=
  ∃ s, Impl.infer e program = .ok s ∧ (∃ u,s.Instance u) ∧
    (∀ u,s.Instance u → Typing e program u) ∧
    ∀ t, Typing e program t → ∃ u,s.Instance u ∧ Subtype u t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem selected_input_field_reaches_its_own_output_principally :
    ReturnsPrincipal env source := by
  have decision : (SharedSourceChecksC711.raw env source).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 2000000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer env (.app select payload) decision
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem the_selected_bool_argument_field_cannot_be_retyped :
    ¬ ∃ t, Typing wrongEnv (.lam (.app select wrongPayload)) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2000000 in cbv

#print axioms different_fields_of_the_record_argument_have_independent_typing
#print axioms selected_input_field_reaches_its_own_output_principally
#print axioms the_selected_bool_argument_field_cannot_be_retyped
end Yulang.Goal.ArgumentRecordSourceC723

namespace Yulang.Goal.RecordClosureArgumentC724

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callback : AnnotationTy (Fin 0) :=
  .arrow (.record [(9,.arrow .bool (.record [(7,.int),(8,.bool)]))]) .int
private abbrev env : Env := ⟨[contract,⟨0,callback⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 2),(8,.var 0)])
private abbrev storedClosure := Expr.record [(9,closure)]
private abbrev initializer := Expr.lam (.lam (.app (.var 0) storedClosure))
private abbrev peer := Expr.lam (.lam (.lit (.int 1)))
private abbrev observe := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) (.var 3))
private abbrev payload := Expr.record [(0,initializer),(1,peer),(2,identity),(3,observe)]
private abbrev program := Expr.lam (.app select payload)

private abbrev inputView : Demand := .arrow .bool (.record (.cons 7 .int (.cons 8 .bool .nil)))
private abbrev inputType : MonoTy := .arrow .bool (.record (.cons 7 .int (.cons 8 .bool .nil)))
private abbrev storedView : Demand := .record (.cons 9 inputView .nil)
private abbrev storedType : MonoTy := .record (.cons 9 inputType .nil)
private abbrev fType : MonoTy := .arrow storedView .int
private abbrev fDemand : Demand := .arrow storedType .int
private abbrev state : MonoTy := .arrow .int (.arrow fDemand .int)
private abbrev stateDemand : Demand := .arrow .int (.arrow fType .int)

private abbrev requested : Demand := .record (.cons 0 stateDemand (.cons 1 stateDemand
  (.cons 2 (.arrow state stateDemand) (.cons 3 (.arrow state .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 state (.cons 1 state
  (.cons 2 (.arrow stateDemand state) (.cons 3 (.arrow stateDemand .int) .nil))))

theorem passes_a_closure_with_a_captured_argument_declaratively :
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
  have first : LocalTyping [] (.parameter .bool :: captured) (.var 2) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have second : LocalTyping [] (.parameter .bool :: captured) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have closedShape : LocalTyping [] captured closure inputType :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons first (FieldsTyping.cons second FieldsTyping.nil)))
  have packaged : LocalTyping [] captured storedClosure storedType :=
    LocalTyping.record (FieldsTyping.cons closedShape FieldsTyping.nil)
  have proc : LocalTyping [] captured (.var 0) fType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fType))
  have initialized : LocalTyping [] ctx initializer state :=
    LocalTyping.lam (LocalTyping.lam (LocalTyping.app proc
      (LocalTyping.check packaged ((GroundCheck.accepts_iff _ _).mp rfl))))
  have constant : LocalTyping [] ctx peer state :=
    LocalTyping.lam (LocalTyping.lam LocalTyping.lit)
  have step : LocalTyping [] ctx identity (.arrow stateDemand state : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees state)))
  have observerState : LocalTyping [] (.parameter stateDemand::ctx) (.var 0) state :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees state))
  have supplied : LocalTyping [] (.parameter stateDemand::ctx) (.var 3) fType :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance callback))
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


private abbrev wrongCallback : AnnotationTy (Fin 0) :=
  .arrow (.record [(9,.arrow .bool (.record [(7,.bool),(8,.bool)]))]) .int
private abbrev wrongEnv : Env := ⟨[contract,⟨0,wrongCallback⟩],[]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem actual_supplied_closure_has_a_sound_principal_scheme :
    ∃ s, Impl.infer env program = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env program u) ∧
      ∀ t, Typing env program t → ∃ u,s.Instance u ∧ Subtype u t := by
  have yes : (SharedSourceChecksC711.raw env program).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 2000000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer env (.app select payload) yes
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem callback_cannot_reinterpret_the_captured_int_field :
    ¬ ∃ t, Typing wrongEnv program t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2000000 in cbv

#print axioms passes_a_closure_with_a_captured_argument_declaratively
#print axioms actual_supplied_closure_has_a_sound_principal_scheme
#print axioms callback_cannot_reinterpret_the_captured_int_field
end Yulang.Goal.RecordClosureArgumentC724

namespace Yulang.Goal.ChoiceClosureArgumentC724

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callback : AnnotationTy (Fin 0) := .arrow (.arrow .bool (.record [(7,.int),(8,.bool)])) .int
private abbrev env : Env := ⟨[contract,⟨0,callback⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev thin := Expr.lam (.record [(7,.var 2),(8,.var 0)])
private abbrev wide := Expr.lam (.record [(7,.var 2),(8,.var 0),(9,.lit .unit)])
private abbrev closure := Expr.caseE (.lit .unit) [(.wildcard,wide),(.wildcard,thin)]
private abbrev initializer := Expr.lam (.lam (.app (.var 0) closure))
private abbrev peer := Expr.lam (.lam (.lit (.int 1)))
private abbrev observe := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) (.var 3))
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

theorem passes_a_closure_with_a_captured_argument_declaratively :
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
  have first : LocalTyping [] (.parameter .bool :: captured) (.var 2) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have second : LocalTyping [] (.parameter .bool :: captured) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have narrow : LocalTyping [] captured thin inputType :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons first (FieldsTyping.cons second FieldsTyping.nil)))
  let full : RecordTy Empty .producer := .cons 7 .int (.cons 8 .bool (.cons 9 .unit .nil))
  let short : RecordTy Empty .producer := .cons 7 .int (.cons 8 .bool .nil)
  have width : Subtype (.record full) (.record short) := by
    apply RecordOrder.covariant
    intro l demand seen
    by_cases one : 7 = l
    · subst l
      have eq : (.int : MonoTy) = demand := by simpa [short,CastExtension.fieldAt] using seen
      subst demand
      exact ⟨.int,by simp [full,CastExtension.fieldAt],Order.subtype_refl _⟩
    · by_cases two : 8 = l
      · subst l
        have eq : (.bool : MonoTy) = demand := by simpa [short,CastExtension.fieldAt] using seen
        subst demand
        exact ⟨.bool,by simp [full,CastExtension.fieldAt],Order.subtype_refl _⟩
      · simp [short,CastExtension.fieldAt,one,two] at seen
  have wideOne : LocalTyping [] captured wide inputType :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.record (FieldsTyping.cons first
        (FieldsTyping.cons second (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil)))) width)
  have closedShape : LocalTyping [] captured closure inputType :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,wide),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl wideOne (ArmsTyping.cons (locals := []) rfl narrow ArmsTyping.nil))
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
  have supplied : LocalTyping [] (.parameter stateDemand::ctx) (.var 3) fType :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance callback))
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


private abbrev wrongWide := Expr.lam (.record [(7,.lit (.bool true)),(8,.var 0),(9,.lit .unit)])
private abbrev badClosure := Expr.caseE (.lit .unit) [(.wildcard,wrongWide),(.wildcard,thin)]
private abbrev badInit := Expr.lam (.lam (.app (.var 0) badClosure))
private abbrev badPayload := Expr.record [(0,badInit),(1,peer),(2,identity),(3,observe)]
private abbrev badProgram := Expr.lam (.app select badPayload)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem actual_supplied_closure_has_a_sound_principal_scheme :
    ∃ s, Impl.infer env program = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env program u) ∧
      ∀ t, Typing env program t → ∃ u,s.Instance u ∧ Subtype u t := by
  have yes : (SharedSourceChecksC711.raw env program).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 2000000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer env (.app select payload) yes
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem the_inconsistent_branch_is_not_discarded :
    ¬ ∃ t, Typing env badProgram t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2000000 in cbv

#print axioms passes_a_closure_with_a_captured_argument_declaratively
#print axioms actual_supplied_closure_has_a_sound_principal_scheme
#print axioms the_inconsistent_branch_is_not_discarded
end Yulang.Goal.ChoiceClosureArgumentC724

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProjectedClosureProofC725

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callback : AnnotationTy (Fin 0) := .arrow (.arrow .bool (.record [(7,.int),(8,.bool)])) .int
private abbrev env : Env := ⟨[contract,⟨0,callback⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 3),(8,.var 0)])
private abbrev maker := Expr.lam (.record [(9,closure)])
private abbrev makerChoice := Expr.caseE (.lit .unit) [(.wildcard,maker),(.wildcard,maker)]
private abbrev produced := Expr.app makerChoice (.lit .unit)
private abbrev initializer := Expr.lam (.lam (.app (.var 0) (.field produced 9)))
private abbrev peer := Expr.lam (.lam (.lit (.int 1)))
private abbrev observe := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) (.var 3))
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
  have supplied : LocalTyping [] (.parameter stateDemand::ctx) (.var 3) fType :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance callback))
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


private abbrev wrongCallback : AnnotationTy (Fin 0) :=
  .arrow (.arrow .bool (.record [(7,.bool),(8,.bool)])) .int
private abbrev wrongEnv : Env := ⟨[contract,⟨0,wrongCallback⟩],[]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem transported_payload_returns_a_sound_principal_scheme :
    ∃ s, Impl.infer env program = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env program u) ∧
      ∀ t, Typing env program t → ∃ u,s.Instance u ∧ Subtype u t := by
  have yes : (SharedSourceChecksC711.raw env program).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 2600000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer env (.app select payload) yes
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem transport_does_not_erase_the_capture_contradiction :
    ¬ ∃ t, Typing wrongEnv program t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2600000 in cbv

#print axioms projected_callback_argument_has_independent_typing
#print axioms transported_payload_returns_a_sound_principal_scheme
#print axioms transport_does_not_erase_the_capture_contradiction
end Yulang.Goal.ProjectedClosureProofC725
