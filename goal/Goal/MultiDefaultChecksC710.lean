import Goal.ChecksC705
import Goal.SharedSourceChecksC711
import Goal.MixedFormRuntime
import Goal.ApplyPrincipal
import Goal.RemainingC709

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MultiDefaultChecksC710

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def blank : Env := ⟨[],[]⟩

def arms : List (Pattern × Expr) :=
  [(.bind,.var 0),(.wildcard,.lit (.int 8)),(.bind,.var 0)]

def unitOrInt : MonoTy := .union .unit .int

def closed : Expr := .caseE (.lit .unit) arms
def inside : Expr := .lam closed
def captures : Expr := .lam (.caseE (.app (.lam (.var 0)) (.var 0))
  [(.bind,.record [(0,.var 0),(1,.var 1)]),
   (.wildcard,.record [(0,.var 0),(1,.var 0)]),
   (.bind,.record [(0,.var 0),(1,.var 1)])])

theorem typed_three_arms :
    Typing blank closed unitOrInt := by
  apply ClosedCase.localTypingWithCover blank _ (.lit .unit) .unit unitOrInt arms (by simp [arms])
  · exact Or.inl ⟨(.bind,.var 0),List.mem_cons_self,rfl⟩
  · exact LocalTyping.lit
  · have a : Subtype (.unit : MonoTy) unitOrInt :=
      fun c d hp => ((Order.accepts_union_iff _ _ _ _).mp hp).1
    have b : Subtype (.int : MonoTy) unitOrInt :=
      fun c d hp => ((Order.accepts_union_iff _ _ _ _).mp hp).2
    have byBind : LocalTyping blank.enums [.mono .unit] (.var 0) unitOrInt :=
      LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono) a
    exact ArmsTyping.cons (locals := [.unit]) rfl byBind
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.subsume (LocalTyping.lit (value := .int 8)) b)
        (ArmsTyping.cons (locals := [.unit]) rfl byBind ArmsTyping.nil))

theorem three_arms_mixed_frontend :
    ∃ packet, MixedMono.emit (n := MixedMono.bodyWidth blank inside) blank
      (MixedMono.bank blank inside) [] 0 inside = some packet := by
  apply MixedMono.source_has_packet
  change True ∧ ∃ mode, MixedMono.caseHead blank arms = some mode ∧
    MixedMono.PlainArms blank [true] mode arms
  exact ⟨True.intro,none,rfl,
    [none],rfl,(show 0 < 2 from by decide),[],rfl,True.intro,[none],rfl,(show 0 < 2 from by decide),True.intro⟩

theorem lexical_and_public_agree_in_closed_match :
    ∃ scheme, MixedMono.runLexical blank closed = some scheme ∧ Impl.infer blank closed = .ok scheme := by
  let agrees := match MixedMono.runLexical blank closed with
    | none => false
    | some s => decide (Impl.infer blank closed = Except.ok s)
  have yes : agrees = true := by decide +kernel
  cases raw : MixedMono.runLexical blank closed with
  | none => simp [agrees,raw] at yes
  | some s =>
    have h : decide (Impl.infer blank closed = Except.ok s) = true := by
      simpa only [agrees,raw] using yes
    exact ⟨s,rfl,of_decide_eq_true h⟩

theorem principal_on_three_arms :
    ∃ scheme, Impl.infer blank closed = .ok scheme ∧
      ∀ t, Typing blank closed t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨scheme,_,seen⟩ := lexical_and_public_agree_in_closed_match
  exact ⟨scheme,seen,ApplyPrincipal.returned_is_principal _ _ _ seen⟩

def succeeds (term : Expr) : Bool :=
  match Impl.infer blank term with | .ok _ => true | _ => false

def missingScrutinee : Expr := .lam (.caseE (.var 1) arms)
def invalidUnreached : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,.lit .unit),(.bind,.var 2)])
def unknownTag : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,.lit .unit),(.ctor 8 0 0,.lit .unit)])
def emptyArms : Expr := .lam (.caseE (.lit .unit) [])

#guard succeeds closed
#guard succeeds inside
#guard succeeds captures
#guard !succeeds missingScrutinee
#guard !succeeds invalidUnreached
#guard !succeeds unknownTag
#guard !succeeds emptyArms

#print axioms typed_three_arms
#print axioms three_arms_mixed_frontend
#print axioms lexical_and_public_agree_in_closed_match
#print axioms principal_on_three_arms
end Yulang.Goal.MultiDefaultChecksC710

namespace Yulang.Goal.AuthoredProductSourceC723
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId := Expr.lam (.record [(7,.var 0),(8,.var 0)])
private abbrev constInt := Expr.lam (.record [(7,.lit (.int 1)),(8,.lit (.int 1))])
private abbrev observe := Expr.lam (.field (.app (.var 0) (.lit (.int 0))) 8)
private abbrev payload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 7 .int (.cons 8 .int .nil))
private abbrev requiredRecord : Demand := .record (.cons 7 .int (.cons 8 .int .nil))
private abbrev sigma : MonoTy := .arrow .int valueRecord
private abbrev delta : Demand := .arrow .int requiredRecord
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem two_field_copy_has_independent_typing :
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
  have read : LocalTyping [] (.parameter .int :: ctx) (.var 0) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons read (FieldsTyping.cons read FieldsTyping.nil)))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons LocalTyping.lit
      (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil)))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have called : LocalTyping [] (.parameter delta::ctx)
      (.app (.var 0) (.lit (.int 0))) valueRecord :=
    LocalTyping.app target (LocalTyping.check LocalTyping.lit ((GroundCheck.accepts_iff .int .int).mp rfl))
  have observedRow : LocalTyping [] (.parameter delta::ctx)
      (.app (.var 0) (.lit (.int 0))) (.record (.cons 8 .int .nil) : MonoTy) :=
    LocalTyping.subsume called (RecordOrder.singletonProjection _ 8 .int rfl)
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.field observedRow)
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))


private abbrev boolContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev badEnv : Env := ⟨[boolContract],[]⟩
private abbrev mixedPeer := Expr.lam (.record [(7,.lit (.int 1)),(8,.lit (.bool true))])
private abbrev badPayload := Expr.record [(0,wrapId),(1,mixedPeer),(2,idExpr),(3,observe)]
private abbrev badSource := Expr.lam (.app select badPayload)
private abbrev nestedWrap :=
  Expr.lam (.record [(7,.record [(4,.var 0),(9,.var 0)]),(8,.var 0)])
private abbrev nestedGood :=
  Expr.lam (.record [(7,.record [(4,.lit (.int 1)),(9,.lit (.int 1))]),(8,.lit (.int 1))])
private abbrev nestedBad :=
  Expr.lam (.record [(7,.record [(4,.lit (.int 1)),(9,.lit (.bool true))]),(8,.lit (.int 1))])
private abbrev nestedObserve := Expr.lam (.field (.field (.app (.var 0) (.lit (.int 0))) 7) 9)
private abbrev nestedPayload := Expr.record [(0,nestedWrap),(1,nestedGood),(2,idExpr),(3,nestedObserve)]
private abbrev nestedBadPayload := Expr.record [(0,nestedWrap),(1,nestedBad),(2,idExpr),(3,nestedObserve)]

private abbrev ReturnsPrincipal (e : Env) (source : Expr) :=
  ∃ s, Impl.infer e source = .ok s ∧ (∃ u,s.Instance u) ∧
    (∀ u,s.Instance u → Typing e source u) ∧
    ∀ t, Typing e source t → ∃ u,s.Instance u ∧ Subtype u t

private theorem inferred_from_original (e : Env) (body : Expr)
    (decision : (SharedSourceChecksC711.raw e (.lam body)).bind GraphNormalize.decision = some true) :
    ReturnsPrincipal e (.lam body) := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer e body decision
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem actual_two_field_copy_is_sound_and_principal : ReturnsPrincipal env source := by
  apply inferred_from_original
  set_option cbv.maxSteps 1000000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem actual_second_field_cannot_be_bool : ¬ ∃ t, Typing badEnv badSource t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1000000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem actual_nested_product_is_sound_and_principal :
    ReturnsPrincipal env (.lam (.app select nestedPayload)) := by
  apply inferred_from_original
  set_option cbv.maxSteps 1000000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem actual_nested_product_cannot_be_bool :
    ¬ ∃ t, Typing badEnv (.lam (.app select nestedBadPayload)) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1000000 in cbv

#print axioms two_field_copy_has_independent_typing
#print axioms actual_two_field_copy_is_sound_and_principal
#print axioms actual_second_field_cannot_be_bool
#print axioms actual_nested_product_is_sound_and_principal
#print axioms actual_nested_product_cannot_be_bool
end Yulang.Goal.AuthoredProductSourceC723

namespace Yulang.Goal.ReturnTreeSourceC723
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev x := Expr.var 0
private abbrev i := Expr.lit (.int 1)
private abbrev b := Expr.lit (.bool true)
private abbrev choice (left right : Expr) :=
  Expr.caseE (.lit .unit) [(.wildcard,left),(.wildcard,right)]
private abbrev constantSibling :=
  Expr.record [(7,b),(8,x)]
private abbrev heterogeneous :=
  choice (.record [(8,x)]) (.record [(7,x),(8,x)])
private abbrev fieldChoice :=
  Expr.record [(7,choice x x),(8,x)]
private abbrev payload (body peer : Expr) (label : Nat) :=
  Expr.record [(0,.lam body),(1,.lam peer),(2,.lam x),
    (3,.lam (.field (.app x (.lit (.int 0))) label))]
private abbrev contract (result : AnnotationTy (Fin 1)) : Signature :=
  ⟨1,.arrow (.record [(0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),
    (3,.arrow (.param 0) result)]) .unit⟩
private abbrev env : Env := ⟨[contract .int],[]⟩
private abbrev badEnv : Env := ⟨[contract .bool],[]⟩
private abbrev src (body peer : Expr) (label : Nat) := Expr.lam (.app select (payload body peer label))
private abbrev PrincipalReturn (env : Env) (source : Expr) :=
  ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
    (∀ u,s.Instance u → Typing env source u) ∧
    ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t

private theorem exact_true (e : Env) (body : Expr)
    (decision : (SharedSourceChecksC711.raw e (.lam body)).bind GraphNormalize.decision = some true) :
    PrincipalReturn e (.lam body) := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer e body decision
  obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem constant_sibling_does_not_become_the_copied_field :
    PrincipalReturn env (src constantSibling (.record [(7,b),(8,i)]) 8) := by
  apply exact_true
  set_option cbv.maxSteps 1200000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem heterogeneous_alternatives_return_a_principal_scheme :
    PrincipalReturn env (src heterogeneous (.record [(8,i)]) 8) := by
  apply exact_true
  set_option cbv.maxSteps 1200000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem additional_branch_field_does_not_hide_the_bool_contradiction :
    ¬ ∃ t, Typing badEnv (src heterogeneous (.record [(8,b)]) 8) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1200000 in cbv

#print axioms constant_sibling_does_not_become_the_copied_field
#print axioms heterogeneous_alternatives_return_a_principal_scheme
#print axioms additional_branch_field_does_not_hide_the_bool_contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem case_inside_a_record_field_returns_a_principal_scheme :
    PrincipalReturn env (src fieldChoice (.record [(7,i),(8,i)]) 7) := by
  apply exact_true
  set_option cbv.maxSteps 1200000 in cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem the_field_case_cannot_turn_int_into_bool :
    ¬ ∃ t, Typing badEnv (src fieldChoice (.record [(7,b),(8,i)]) 7) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1200000 in cbv

#print axioms case_inside_a_record_field_returns_a_principal_scheme
#print axioms the_field_case_cannot_turn_int_into_bool

end Yulang.Goal.ReturnTreeSourceC723
