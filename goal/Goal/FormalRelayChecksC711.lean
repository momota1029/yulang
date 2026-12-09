import Goal.ApplyPrincipal
import Goal.GraphRuntimeC712
import Goal.CaseArgumentChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FormalRelayChecksC711

open CaseArgumentChecksC711 (acceptsInt intRow intReq field0)

def env : Env := ⟨[acceptsInt],[]⟩
abbrev fnTy : MonoTy := .arrow .int .bool
abbrev fnReq : Demand := PolarView.demandView fnTy
abbrev ambient : List Binding := env.locals.map Binding.signature
abbrev outer : List Binding := .parameter intReq :: ambient
abbrev inner : List Binding := .parameter fnReq :: outer

def source : Expr :=
  .lam (.app (.lam (.app (.var 0) (field0 (.var 1)))) (.var 1))

theorem original_source_typing : Typing env source (.arrow intReq .bool) := by
  have callable : LocalTyping [] inner (.var 0) fnTy :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fnTy))
  have row : LocalTyping [] inner (.var 1) intRow :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees intRow))
  have payload : LocalTyping [] inner (field0 (.var 1)) (.int : Demand) :=
    LocalTyping.check (LocalTyping.field row) ((GroundCheck.accepts_iff _ _).mp rfl)
  have input : LocalTyping [] outer (.var 1) fnTy :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.app (LocalTyping.lam (LocalTyping.app callable payload))
    (LocalTyping.check input ((GroundCheck.accepts_iff _ _).mp rfl)))

def returned (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

#guard returned source

def invalid : Expr := .lam (.app (.lam (.app (.var 0) (field0 (.var 1)))) (.lit (.bool false)))
#guard !returned invalid

#guard (SharedSourceChecksC711.raw env source).any LexicalWitness.checksFormal

def viaIdentity : Expr :=
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (field0 (.var 1)) (.var 0))))
    (.lit (.int 3)))

abbrev callbackRow : MonoTy := .record (.cons 0 fnTy .nil)
abbrev callbackRowReq : Demand := PolarView.demandView callbackRow
abbrev callbackOuter : List Binding := .parameter callbackRowReq :: ambient
abbrev callbackInner : List Binding := .parameter .int :: callbackOuter

theorem identity_source_typing : Typing env viaIdentity (.arrow callbackRowReq .bool) := by
  have row : LocalTyping [] callbackInner (.var 1) callbackRow :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees callbackRow))
  have demanded : LocalTyping [] callbackInner (.var 0) (.int : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  have callback : LocalTyping [] callbackOuter
      (.lam (.app (field0 (.var 1)) (.var 0))) fnTy :=
    LocalTyping.lam (LocalTyping.app (LocalTyping.field row) demanded)
  have idBody : LocalTyping [] (.parameter fnReq::callbackOuter) (.var 0) fnTy :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fnTy))
  have applied : LocalTyping [] callbackOuter
      (.app (.lam (.var 0)) (.lam (.app (field0 (.var 1)) (.var 0)))) fnTy :=
    LocalTyping.app (LocalTyping.lam idBody)
      (LocalTyping.check callback ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.lam (LocalTyping.app applied (LocalTyping.check
    (LocalTyping.lit (value := .int 3)) ((GroundCheck.accepts_iff _ _).mp rfl)))

#guard returned viaIdentity

#print axioms original_source_typing
#print axioms identity_source_typing

end Yulang.Goal.FormalRelayChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DirectOpenCallbackProof

private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev callback : AnnotationTy (Fin 0) := .arrow (.arrow .bool (.record [(7,.int),(8,.bool)])) .int
private abbrev env : Env := ⟨[contract,⟨0,callback⟩],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev identity := Expr.lam (.var 0)
private abbrev closure := Expr.lam (.record [(7,.var 2),(8,.var 0)])
private abbrev directRow := Expr.record [(9,closure)]
private abbrev produced := Expr.caseE (.lit .unit) [(.wildcard,directRow),(.wildcard,directRow)]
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
  have first : LocalTyping [] (.parameter .bool :: captured) (.var 2) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have second : LocalTyping [] (.parameter .bool :: captured) (.var 0) (.bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.bool : MonoTy)))
  have capturedClosure : LocalTyping [] captured closure inputType :=
    LocalTyping.lam (LocalTyping.record
      (FieldsTyping.cons first (FieldsTyping.cons second FieldsTyping.nil)))
  let wrapper : MonoTy := .record (.cons 9 inputType .nil)
  have written : LocalTyping [] captured directRow wrapper :=
    LocalTyping.record (FieldsTyping.cons capturedClosure FieldsTyping.nil)
  have built : LocalTyping [] captured produced wrapper :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,directRow),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl written
        (ArmsTyping.cons (locals := []) rfl written ArmsTyping.nil))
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
end Yulang.Goal.DirectOpenCallbackProof
