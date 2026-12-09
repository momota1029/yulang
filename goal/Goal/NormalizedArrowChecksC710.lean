import Goal.GraphRuntimeC712
import Goal.ApplyPrincipal
import Goal.ClosedBounds

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.NormalizedArrowChecksC710

abbrev reqA : Demand := .arrow .int .unit
abbrev reqB : Demand := .arrow .bool .unit
abbrev wanted : MonoTy := .union (.arrow reqA .unit) (.arrow reqB .unit)
abbrev source : MonoTy := ArrowUnion.prepare wanted

theorem old_positive_paths_miss :
    SubtypeWitness.checkAt (GroundCheck.nodeCount source+GroundCheck.nodeCount wanted) source wanted = false ∧
      RecordDecision.check source wanted = none := ⟨rfl,rfl⟩

theorem supported_fragment_has_not_been_inflated : RecordDecision.supported wanted = false := rfl

theorem higher_order_join_is_now_checked : SubtypeWitness.check source wanted = true := rfl

theorem arbitrary_casts_are_preserved : Subtype source wanted :=
  SubtypeWitness.check_sound _ _ higher_order_join_is_now_checked

abbrev packaged : Scheme :=
  ⟨0,[.subtype
    (source.subst (fun _ v => Empty.elim v))
    (wanted.subst (fun _ v => Empty.elim v))],.unit⟩

theorem checked_packet_has_a_model : ∃ u, packaged.Instance u :=
  LexicalWitness.witnessed _ rfl

#print axioms old_positive_paths_miss
#print axioms arbitrary_casts_are_preserved
#print axioms checked_packet_has_a_model
end Yulang.Goal.NormalizedArrowChecksC710

namespace Yulang.Goal.ClosureArgumentC724

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callback : AnnotationTy (Fin 0) := .arrow (.arrow .bool (.record [(7,.int),(8,.bool)])) .int
private abbrev env : Env := ⟨[contract,⟨0,callback⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 2),(8,.var 0)])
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
  have closedShape : LocalTyping [] captured closure inputType :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons first (FieldsTyping.cons second FieldsTyping.nil)))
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
end Yulang.Goal.ClosureArgumentC724

namespace Yulang.Goal.UnionCallbackC724

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callbackLeft : AnnotationTy (Fin 0) := .arrow (.arrow .bool (.record [(7,.int)])) .int
private abbrev callbackRight (wrong : Bool) : AnnotationTy (Fin 0) :=
  .arrow (.arrow .unit (.record [(7,if wrong then .bool else .int)])) .int
private abbrev env (wrong : Bool) : Env := ⟨[contract,⟨0,callbackLeft⟩,⟨0,callbackRight wrong⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 2),(8,.var 0)])
private abbrev initializer := Expr.lam (.lam (.app (.var 0) closure))
private abbrev peer := Expr.lam (.lam (.lit (.int 1)))
private abbrev chosenArgument :=
  Expr.caseE (.lit .unit) [(.wildcard,.var 3),(.wildcard,.var 4)]
private abbrev observe := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) chosenArgument)
private abbrev payload := Expr.record [(0,initializer),(1,peer),(2,identity),(3,observe)]
private abbrev program := Expr.lam (.app select payload)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem alternative_callbacks_keep_both_input_requirements :
    ∃ s, Impl.infer (env false) program = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing (env false) program u) ∧
      ∀ t, Typing (env false) program t → ∃ u,s.Instance u ∧ Subtype u t := by
  have yes : (SharedSourceChecksC711.raw (env false) program).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 2400000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer (env false) (.app select payload) yes
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem one_incompatible_callback_branch_refutes_the_source :
    ¬ ∃ t, Typing (env true) program t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 2400000 in cbv

#print axioms alternative_callbacks_keep_both_input_requirements
#print axioms one_incompatible_callback_branch_refutes_the_source
end Yulang.Goal.UnionCallbackC724
