import Goal.SharedSourceChecksC711
import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DefaultCaseChecksC709

def blank : Env := ⟨[],[]⟩

def originalInput : Expr := .lam (.caseE (.app (.lam (.var 0)) (.var 0))
    [(.bind,.record [(0,.var 0),(1,.var 1)])])

def wildcardKeepsPosition : Expr := .lam (.caseE (.lit .unit) [(.wildcard,.var 0)])
def wildcardUnusedBad : Expr := .lam (.caseE (.var 20) [(.wildcard,.lit .unit)])
def tags : Env := ⟨[⟨0,.arrow .int .unit⟩,⟨0,.arrow .bool .unit⟩],[]⟩

def bindDoesNotGeneralize : Expr :=
  .lam (.caseE (.lam (.var 0)) [(.bind,
    .record [(0,.app (.var 2) (.app (.var 0) (.lit (.int 2)))),
             (1,.app (.var 3) (.app (.var 0) (.lit (.bool false))))])])

def succeeds (env : Env) (term : Expr) : Bool :=
  match Impl.infer env term with
  | .ok _ => true
  | _ => false

#guard succeeds blank originalInput
#guard succeeds blank wildcardKeepsPosition
#guard !succeeds blank wildcardUnusedBad
-- This is a diagnostic for future search, not a proof that the source is ill-typed.
#guard !succeeds tags bindDoesNotGeneralize

theorem original_bind_type :
    Typing blank originalInput (.arrow .unit (.record (.cons 0 .unit (.cons 1 .unit .nil)))) := by
  apply LocalTyping.lam
  have binder : BindingTyping [] (.parameter .unit) (Ty.unit : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy))
  have anyUnit : BindingTyping [] (.parameter .unit) (Ty.unit : Demand) :=
    BindingTyping.parameter (fun _ _ _ h => h)
  apply DefaultCase.bind (input := .unit)
  · exact LocalTyping.app (input := .unit) (LocalTyping.lam (LocalTyping.var rfl binder))
      (LocalTyping.var rfl anyUnit)
  · exact LocalTyping.record (.cons (LocalTyping.var rfl BindingTyping.mono)
      (.cons (LocalTyping.var rfl binder) .nil))

theorem actual_case_result_is_principal :
    ∃ scheme, Impl.infer blank originalInput = .ok scheme ∧
      ∀ t, Typing blank originalInput t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  have ok : ∃ scheme, Impl.infer blank originalInput = .ok scheme := by
    exact Impl.complete_infer _ _ _ original_bind_type
  obtain ⟨scheme,result⟩ := ok
  exact ⟨scheme,result,ApplyPrincipal.returned_is_principal blank _ scheme result⟩

end Yulang.Goal.DefaultCaseChecksC709

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.OpenCallbackProofC725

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
private abbrev invokingCallback := Expr.lam (.field (.app (.var 0) (.lit (.bool true))) 7)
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
  have k : LocalTyping [] nested (.var 0) inputType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees inputType))
  have result : LocalTyping [] nested (.app (.var 0) (.lit (.bool true)))
      (.record (.cons 7 .int (.cons 8 .bool .nil)) : MonoTy) :=
    LocalTyping.app k (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .bool .bool).mp rfl))
  have field : LocalTyping [] nested (.app (.var 0) (.lit (.bool true)))
      (.record (.cons 7 .int .nil) : MonoTy) :=
    LocalTyping.subsume result (RecordOrder.singletonProjection _ _ _ rfl)
  have supplied : LocalTyping [] (.parameter stateDemand::ctx) invokingCallback fType :=
    LocalTyping.lam (LocalTyping.field field)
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



set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem unannotated_callback_returns_a_sound_principal_scheme :
    ∃ s, Impl.infer env program = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env program u) ∧
      ∀ t, Typing env program t → ∃ u,s.Instance u ∧ Subtype u t := by
  have yes : (SharedSourceChecksC711.raw env program).bind GraphNormalize.decision = some true := by
    set_option cbv.maxSteps 3500000 in cbv
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer env (.app select payload) yes
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

private abbrev conflictingCallback := Expr.lam (.field (.app (.var 0) (.lit (.bool true))) 8)
private abbrev conflictObserver := Expr.lam (.app (.app (.var 0) (.lit (.int 1))) conflictingCallback)
private abbrev conflictPayload := Expr.record [(0,initializer),(1,peer),(2,identity),(3,conflictObserver)]
private abbrev conflictingProgram := Expr.lam (.app select conflictPayload)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem unannotated_callback_cannot_offer_bool_as_the_required_int :
    ¬ ∃ t, Typing env conflictingProgram t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 3500000 in cbv

#print axioms unannotated_callback_cannot_offer_bool_as_the_required_int
#print axioms unannotated_callback_returns_a_sound_principal_scheme
#print axioms projected_callback_argument_has_independent_typing
end Yulang.Goal.OpenCallbackProofC725
