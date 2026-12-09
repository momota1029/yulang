import Goal.GraphRuntimeC712
import Goal.ApplyPrincipal
import Goal.SearchChecksC709

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Yulang.Goal.NestedCaseChecksC710

def env : Env := ⟨[],[]⟩
def program : Expr := .lam (.letE (.app (.lam (.var 0)) (.var 0))
  (.record [
    (0,.field (.field (.var 0) 0) 2),
    (1,.field (.field (.var 0) 0) 3),
    (2,.field (.field (.var 0) 1) 4)]))

abbrev scheme : Scheme :=
  ⟨13,[.subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
       .subtype (.param 5) (.record (.cons 2 (.param 4) .nil)),
       .subtype (.param 1) (.record (.cons 0 (.param 5) .nil)),
       .subtype (.param 8) (.record (.cons 3 (.param 7) .nil)),
       .subtype (.param 1) (.record (.cons 0 (.param 8) .nil)),
       .subtype (.param 11) (.record (.cons 4 (.param 10) .nil)),
       .subtype (.param 1) (.record (.cons 1 (.param 11) .nil))],
    .arrow (.param 0) (.record (.cons 0 (.param 4) (.cons 1 (.param 7) (.cons 2 (.param 10) .nil))))⟩

def raw : Lexical.Packet 13 := ⟨scheme.body,scheme.bounds,[]⟩

theorem actual_packet :
    MixedMono.emit (n := 13) env (MixedMono.bank env program) [] 0 program = some raw := rfl

abbrev subFirst : MonoTy := .record (.cons 2 .unit (.cons 3 .unit .nil))
abbrev subSecond : MonoTy := .record (.cons 4 .unit .nil)
abbrev whole : MonoTy := .record (.cons 0 subFirst (.cons 1 subSecond .nil))
abbrev outputs : MonoTy := .record (.cons 0 .unit (.cons 1 .unit (.cons 2 .unit .nil)))
abbrev resultType : MonoTy := Ty.arrow (PolarView.demandView whole) outputs

def pieces (i : Fin 13) : MonoTy :=
  if i.val < 3 then whole
  else if i.val == 5 || i.val == 8 then subFirst
  else if i.val == 11 then subSecond
  else .unit

def witness : Lexical.Assignment 13 := fun
  | .producer,i => pieces i
  | .demand,i => PolarView.demandView (pieces i)

theorem finite_model : scheme.Instance resultType :=
  LexicalWitness.checked_instance scheme witness
    (fun i => PolarView.demandView_guarantees (pieces i)) rfl

theorem original_type : Typing env program resultType := by
  obtain ⟨a,coherent,bounds,same⟩ := finite_model
  have here := MixedMono.emit_sound env (MixedMono.bank env program) a coherent program [] [] _ 0 raw
    .base actual_packet (fun c h => by cases c <;> exact bounds _ h) (by simp [raw])
  change raw.body.subst a = resultType at same
  rw [same] at here
  exact here

def oldChecks : Bool :=
  (LexicalWitness.proposals scheme).any (LexicalWitness.verifies scheme) ||
    LexicalWitness.verifies scheme (LexicalWitness.combinedProjectionProposal scheme) ||
    LexicalWitness.checksMixed scheme

#guard !oldChecks
#guard LexicalWitness.checksNested scheme
local instance {α : Type} [DecidableEq α] : DecidableEq (Bound α) :=
  fun a b => match a,b with
  | .subtype p q,.subtype r s => decidable_of_iff (p = r ∧ q = s) (by simp)
  | .accepts p q,.accepts r s => decidable_of_iff (p = r ∧ q = s) (by simp)
  | .subtype _ _,.accepts _ _ => isFalse (by intro no; cases no)
  | .accepts _ _,.subtype _ _ => isFalse (by intro no; cases no)

def samePacket (returned : Scheme) : Bool :=
  if h : returned.parameters = scheme.parameters then
    decide ((h ▸ returned.body) = scheme.body) && decide ((h ▸ returned.bounds) = scheme.bounds)
  else false

#guard match Impl.infer env program with
  | .ok returned => samePacket returned
  | _ => false

/-- The witness rule does not modify the public instance relation. In
particular, any actual return of the whole packet covers the known type. -/
theorem actual_nested_result_covers (returned : Impl.infer env program = .ok scheme)
    (target : MonoTy) (typed : Typing env program target) :
    ∃ u, scheme.Instance u ∧ Subtype u target :=
  ApplyPrincipal.returned_is_principal env program scheme returned target typed

def withCycle : List (Bound (Fin 3)) :=
  [.subtype (.param 0) (.record (.cons 4 (.param 1) .nil)),
   .subtype (.param 0) (.record (.cons 4 (.param 2) .nil)),
   .subtype (.param 1) (.record (.cons 4 (.param 0) .nil))]

-- Skipping this choice does not prove the bounds contradictory.
#guard (ProjectionGraph.propose withCycle (fun _ => .any)).isNone

#print axioms actual_packet
#print axioms finite_model
#print axioms original_type
#print axioms actual_nested_result_covers
end Yulang.Goal.NestedCaseChecksC710

namespace Yulang.Goal.CaseCopyFanSourceC722
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)

inductive Width where | two | three | four
private abbrev Width.tail : Width → Nat
  | .two => 1
  | .three => 2
  | .four => 3

private abbrev writtenArms (size : Width) : List (Pattern × Expr) :=
  List.replicate (size.tail + 1) (.wildcard,.var 0)
private abbrev caseSeed (size : Width) :=
  Expr.lam (.caseE (.lit .unit) (writtenArms size))
private abbrev constInt := Expr.lam (.lit (.int 1))
private abbrev observe := Expr.lam (.app (.var 0) (.lit (.int 0)))
private abbrev payload (size : Width) := Expr.record [(0,caseSeed size),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source (size : Width) := Expr.lam (.app select (payload size))

private theorem repeatedArms (ctx : List Binding) (body : LocalTyping [] ctx (.var 0) (.int : MonoTy)) :
    ∀ n, ArmsTyping [] ctx .unit (List.replicate n (.wildcard,.var 0)) .int
  | 0 => ArmsTyping.nil
  | n+1 => ArmsTyping.cons (locals := []) rfl body (repeatedArms ctx body n)

private abbrev sigma : MonoTy := .arrow .int .int
private abbrev delta : Demand := .arrow .int .int
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem case_returning_its_argument_is_independently_typable (size : Width) :
    Typing env (source size) (.arrow .any .unit) := by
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
  have read : LocalTyping [] (.parameter .int :: ctx) (.var 0) .int :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have i : LocalTyping [] ctx (caseSeed size) sigma :=
    LocalTyping.lam (LocalTyping.caseE (LocalTyping.lit (value := .unit))
      (by simp [writtenArms])
      (.inl ⟨(.wildcard,.var 0),by simp [writtenArms],rfl⟩)
      (repeatedArms _ read (size.tail+1)))
  have c : LocalTyping [] ctx constInt sigma := LocalTyping.lam LocalTyping.lit
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.app target (LocalTyping.check LocalTyping.lit
      ((GroundCheck.accepts_iff _ _).mp rfl)))
  have arg : LocalTyping [] ctx (payload size) actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

private def residual (size : Width) : Option Scheme :=
  (SharedSourceChecksC711.raw env (source size)).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem case_copy_reaches_a_sound_principal_scheme (size : Width) :
    ∃ s, Impl.infer env (source size) = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env (source size) u) ∧
      ∀ t, Typing env (source size) t → ∃ u,s.Instance u ∧ Subtype u t := by
  have passed : (residual size).bind GraphNormalize.residualDecision = some true := by
    set_option cbv.maxSteps 1000000 in
      cases size <;> cbv
  cases r : residual size with
  | none => simp [r] at passed
  | some packet =>
    have ok : GraphNormalize.residualDecision packet = some true := by simpa [r] using passed
    obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_working_raw_reaches_infer env (.app select (payload size))
      packet r ok
    obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
    exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (residual .three).bind OpenOutputTrace.decision == some true
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (Impl.infer env (source .four)).isOk
#print axioms case_returning_its_argument_is_independently_typable
#print axioms case_copy_reaches_a_sound_principal_scheme

private abbrev boolContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev badEnv : Env := ⟨[boolContract],[]⟩
private abbrev constBool := Expr.lam (.lit (.bool true))
private abbrev badPayload (size : Width) := Expr.record [(0,caseSeed size),(1,constBool),(2,idExpr),(3,observe)]
private abbrev badSource (size : Width) := Expr.lam (.app select (badPayload size))
private def badResidual (size : Width) : Option Scheme :=
  (SharedSourceChecksC711.raw badEnv (badSource size)).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem case_copy_cannot_turn_int_into_bool (size : Width) : ¬ ∃ t, Typing badEnv (badSource size) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cases size <;> cbv)
  · set_option cbv.maxSteps 1000000 in
      cases size <;> cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (badResidual .three).bind OpenOutputTrace.decision == some false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard !(Impl.infer badEnv (badSource .four)).isOk

#print axioms case_copy_cannot_turn_int_into_bool

end Yulang.Goal.CaseCopyFanSourceC722
namespace Yulang.Goal.CaseCopyBranchCoverageC722

private abbrev packet (extra : List (Bound (Fin 5))) : Scheme := ⟨5,[
  .accepts (.arrow (.inter (.param 0) (.param 1))
    (.union (.param 0) (.union (.param 1) .never))) (.param 2),
  .subtype (.param 2) (.arrow (.param 3) (.param 4)),
  .accepts .int (.param 3),.accepts (.param 4) .int] ++ extra,.unit⟩

set_option maxRecDepth 8192 in
theorem both_case_branches_can_share_the_written_input :
    ∃ t, (packet []).Instance t :=
  (OpenOutputTrace.decision_exact _ true (by cbv)).mp rfl

/- Even a producer lower that was not an argument demand in the second
case branch must travel to the actual output. -/
set_option maxRecDepth 8192 in
theorem a_second_branch_cannot_be_dropped :
    ¬ ∃ t, (packet [.subtype .bool (.param 1)]).Instance t := by
  intro model
  have wrong := (OpenOutputTrace.decision_exact (packet _) false (by cbv)).mpr model
  contradiction

private abbrev crossedReads : Scheme := ⟨6,[
  .accepts (.arrow (.inter (.param 0) (.param 1))
    (.union (.param 0) (.union (.param 5) .never))) (.param 2),
  .subtype (.param 2) (.arrow (.param 3) (.param 4)),
  .accepts .int (.param 3),.accepts (.param 4) .int],.unit⟩

-- An unaligned output occurrence is not a copy of the second input occurrence.
#guard OpenOutputTrace.decision crossedReads == none

#print axioms both_case_branches_can_share_the_written_input
#print axioms a_second_branch_cannot_be_dropped
end Yulang.Goal.CaseCopyBranchCoverageC722
namespace Yulang.Goal.WrappedCaseCopySourceC722
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)

inductive Width where | two | three
private abbrev Width.tail : Width → Nat
  | .two => 1
  | .three => 2

private abbrev writtenArms (size : Width) : List (Pattern × Expr) :=
  List.replicate (size.tail + 1) (.wildcard,.record [(7,.var 0)])
private abbrev caseSeed (size : Width) :=
  Expr.lam (.caseE (.lit .unit) (writtenArms size))
private abbrev constInt := Expr.lam (.record [(7,.lit (.int 1))])
private abbrev observe := Expr.lam (.field (.app (.var 0) (.lit (.int 0))) 7)
private abbrev payload (size : Width) := Expr.record [(0,caseSeed size),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source (size : Width) := Expr.lam (.app select (payload size))

private abbrev valueRecord : MonoTy := .record (.cons 7 .int .nil)
private abbrev requiredRecord : Demand := .record (.cons 7 .int .nil)
private theorem repeatedArms (ctx : List Binding)
    (body : LocalTyping [] ctx (.record [(7,.var 0)]) valueRecord) :
    ∀ n, ArmsTyping [] ctx .unit (List.replicate n (.wildcard,.record [(7,.var 0)])) valueRecord
  | 0 => ArmsTyping.nil
  | n+1 => ArmsTyping.cons (locals := []) rfl body (repeatedArms ctx body n)

private abbrev sigma : MonoTy := .arrow .int valueRecord
private abbrev delta : Demand := .arrow .int requiredRecord
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem wrapped_case_return_is_independently_typable (size : Width) :
    Typing env (source size) (.arrow .any .unit) := by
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
  have read : LocalTyping [] (.parameter .int :: ctx) (.var 0) .int :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have wrapped : LocalTyping [] (.parameter .int :: ctx) (.record [(7,.var 0)]) valueRecord :=
    LocalTyping.record (FieldsTyping.cons read FieldsTyping.nil)
  have i : LocalTyping [] ctx (caseSeed size) sigma :=
    LocalTyping.lam (LocalTyping.caseE (LocalTyping.lit (value := .unit))
      (by simp [writtenArms])
      (.inl ⟨(.wildcard,.record [(7,.var 0)]),by simp [writtenArms],rfl⟩)
      (repeatedArms _ wrapped (size.tail+1)))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.field (LocalTyping.app target (LocalTyping.check LocalTyping.lit
      ((GroundCheck.accepts_iff _ _).mp rfl))))
  have arg : LocalTyping [] ctx (payload size) actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

private def residual (size : Width) : Option Scheme :=
  (SharedSourceChecksC711.raw env (source size)).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem wrapped_case_reaches_a_sound_principal_scheme (size : Width) :
    ∃ s, Impl.infer env (source size) = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env (source size) u) ∧
      ∀ t, Typing env (source size) t → ∃ u,s.Instance u ∧ Subtype u t := by
  have passed : (residual size).bind GraphNormalize.residualDecision = some true := by
    set_option cbv.maxSteps 1000000 in
      cases size <;> cbv
  cases r : residual size with
  | none => simp [r] at passed
  | some packet =>
    have ok : GraphNormalize.residualDecision packet = some true := by simpa [r] using passed
    obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_working_raw_reaches_infer env (.app select (payload size))
      packet r ok
    obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
    exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (residual .three).bind OpenOutputTrace.decision == some true
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (Impl.infer env (source .three)).isOk
#print axioms wrapped_case_return_is_independently_typable
#print axioms wrapped_case_reaches_a_sound_principal_scheme

private abbrev boolContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev badEnv : Env := ⟨[boolContract],[]⟩
private abbrev constBool := Expr.lam (.record [(7,.lit (.bool true))])
private abbrev badPayload (size : Width) := Expr.record [(0,caseSeed size),(1,constBool),(2,idExpr),(3,observe)]
private abbrev badSource (size : Width) := Expr.lam (.app select (badPayload size))
private def badResidual (size : Width) : Option Scheme :=
  (SharedSourceChecksC711.raw badEnv (badSource size)).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem wrapped_case_cannot_change_the_field_to_bool (size : Width) : ¬ ∃ t, Typing badEnv (badSource size) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cases size <;> cbv)
  · set_option cbv.maxSteps 1000000 in
      cases size <;> cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (badResidual .three).bind OpenOutputTrace.decision == some false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard !(Impl.infer badEnv (badSource .three)).isOk

#print axioms wrapped_case_cannot_change_the_field_to_bool

end Yulang.Goal.WrappedCaseCopySourceC722
namespace Yulang.Goal.WrappedCaseBranchCoverageC722

private abbrev wrapped := fun (label : Nat) (i : Fin 7) =>
  (Ty.record (.cons label (.param i) .nil) : Ty (Fin 7) .producer)

private abbrev packet (secondLabel : Nat) (extras : List (Bound (Fin 7))) : Scheme := ⟨7,[
  .accepts (.arrow (.inter (.param 0) (.param 1))
    (.union (wrapped 7 0) (.union (wrapped secondLabel 1) .never))) (.param 2),
  .subtype (.param 2) (.arrow (.param 3) (.param 4)),
  .accepts .int (.param 3),
  .accepts (.param 4) (.param 6),
  .subtype (.param 6) (.record (.cons 7 (.param 5) .nil)),
  .accepts (.param 5) .int] ++ extras,.unit⟩

set_option maxRecDepth 8192 in
theorem the_second_wrapped_branch_also_reaches_the_selected_field :
    ¬ ∃ t, (packet 7 [.subtype .bool (.param 1)]).Instance t := by
  intro model
  have wrong := (OpenOutputTrace.decision_exact (packet 7 _) false (by cbv)).mpr model
  contradiction

-- Reading the first branch is not enough; the second must have its label.
#guard OpenOutputTrace.decision (packet 8 []) == none

#print axioms the_second_wrapped_branch_also_reaches_the_selected_field
end Yulang.Goal.WrappedCaseBranchCoverageC722
namespace Yulang.Goal.NestedPathCopySourceC722
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId := Expr.lam (.record [(7,.record [(8,.var 0)])])
private abbrev constInt := Expr.lam (.record [(7,.record [(8,.lit (.int 1))])])
private abbrev observe := Expr.lam (.field (.field (.app (.var 0) (.lit (.int 0))) 7) 8)
private abbrev payload := Expr.record [(0,wrapId),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 7 (.record (.cons 8 .int .nil)) .nil)
private abbrev requiredRecord : Demand := .record (.cons 7 (.record (.cons 8 .int .nil)) .nil)
private abbrev sigma : MonoTy := .arrow .int valueRecord
private abbrev delta : Demand := .arrow .int requiredRecord
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem nested_record_copy_has_independent_typing :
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
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons
      (LocalTyping.record (FieldsTyping.cons
        (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy))))
        FieldsTyping.nil)) FieldsTyping.nil))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons
      (LocalTyping.record (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil)) FieldsTyping.nil))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.field (LocalTyping.field (LocalTyping.app target (LocalTyping.check LocalTyping.lit
      ((GroundCheck.accepts_iff _ _).mp rfl)))))
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

private def residual : Option Scheme := (SharedSourceChecksC711.raw env source).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem nested_copy_reaches_a_sound_principal_scheme :
    ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env source u) ∧
      ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t := by
  have passed : residual.bind GraphNormalize.residualDecision = some true := by
    set_option cbv.maxSteps 1000000 in cbv
  cases seen : residual with
  | none => simp [seen] at passed
  | some packet =>
    have ok : GraphNormalize.residualDecision packet = some true := by simpa [seen] using passed
    obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_working_raw_reaches_infer env (.app select payload)
      packet seen ok
    obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
    exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

private abbrev boolContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev badEnv : Env := ⟨[boolContract],[]⟩
private abbrev constBool := Expr.lam (.record [(7,.record [(8,.lit (.bool true))])])
private abbrev badPayload := Expr.record [(0,wrapId),(1,constBool),(2,idExpr),(3,observe)]
private abbrev badSource := Expr.lam (.app select badPayload)
private def badResidual :=
  (SharedSourceChecksC711.raw badEnv badSource).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem impossible_bool_after_two_fields_really_has_no_typing : ¬ ∃ t, Typing badEnv badSource t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1000000 in cbv

#guard residual.bind OpenOutputTrace.decision == some true
#guard badResidual.bind OpenOutputTrace.decision == some false
#guard (Impl.infer env source).isOk
#guard !(Impl.infer badEnv badSource).isOk

#print axioms nested_record_copy_has_independent_typing
#print axioms nested_copy_reaches_a_sound_principal_scheme
#print axioms impossible_bool_after_two_fields_really_has_no_typing
end Yulang.Goal.NestedPathCopySourceC722
