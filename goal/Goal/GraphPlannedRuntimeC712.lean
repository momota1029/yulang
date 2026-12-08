import Goal.GraphDomainClosureChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphPlannedRuntimeC712

open Lexical MixedMono

/-- This is about the original input to the actual public entry. A
syntactically available preparation can be used without assuming which
earlier branch failed, or that the proposed witness search succeeded. -/
theorem complete_planned_lambda (env : Env) (body prepared : Expr) (type : MonoTy)
    (planned : ExtendedRewrite.Plan env.locals.length (.lam body) prepared)
    (plain : Plain env [] prepared) (typed : Typing env (.lam body) type)
    (graph : ∀ pack : Packet (bodyWidth env prepared),
      emit env (bank env prepared) [] 0 prepared = some pack → pack.needs = [] →
      GraphNormalize.supported ⟨bodyWidth env prepared,pack.bounds,pack.body⟩ = true) :
    ∃ scheme, Impl.infer env (.lam body) = .ok scheme := by
  have bridge : Typing env (.lam body) type ↔ Typing env prepared type :=
    ExtendedRewrite.readback _ _ (AliasVariables.signaturesLive _ _) (by simpa using planned) type
  obtain ⟨p,t,finished,closed,model,_⟩ :=
    typed_plain_has_ground_model env prepared type plain (bridge.mp typed)
  let actual : Scheme := ⟨bodyWidth env prepared,p.bounds,p.body⟩
  have recovered : LexicalWitness.hasWitness actual = true :=
    GraphRuntimeC712.normalized_search_complete _ (graph p finished closed) ⟨t,model⟩
  have run : runLexical env prepared = some actual := by
    unfold runLexical
    rw [finished]
    change (if p.needs.isEmpty && LexicalWitness.hasWitness actual then some actual else none) = some actual
    simp [closed,recovered]
  obtain ⟨out,got⟩ := AliasRoutes.lexical_succeeds_of_planned_lambda env body prepared actual planned run
  cases earlier : Impl.inferFast env (.lam body) with
  | ok s => exact ⟨s,Impl.keepBase env _ _ (by simp [Impl.inferBase,earlier])⟩
  | error why => exact ⟨out,Impl.keepBase env _ _ (by simp [Impl.inferBase,earlier,got])⟩

abbrev env := CaseArgumentChecksC711.env
def computed : Expr := .caseE (.lit .unit) [(.wildcard,.lit .unit)]
def oldArgument : Expr := .field (.letE computed (.var 1)) 0
def originalBody : Expr := .app (.var 1) oldArgument
def original : Expr := .lam originalBody
def floated : Expr := .lam (.letE computed (.app (.var 2) (.field (.var 1) 0)))

theorem floats_exactly : FloatComputedArgument.under env.locals.length original = floated := rfl

theorem original_typed : Typing env original (.arrow (.record (.cons 0 .int .nil)) .bool) := by
  apply LocalTyping.lam
  let rows : MonoTy := .record (.cons 0 .int .nil)
  let base : List Binding := .parameter (PolarView.demandView rows)::env.locals.map Binding.signature
  have lit : LocalTyping [] base (.lit .unit) (.unit : MonoTy) := LocalTyping.lit
  have computedTyped : LocalTyping [] base computed (.unit : MonoTy) :=
    LocalTyping.caseE lit (by simp)
      (.inl ⟨(.wildcard,.lit .unit),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl lit ArmsTyping.nil)
  have outer : LocalTyping [] (.mono .unit::base) (.var 1) rows :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees rows))
  have arg : LocalTyping [] base oldArgument (.int : MonoTy) :=
    LocalTyping.field (LocalTyping.letMono computedTyped outer)
  have fn : LocalTyping [] base (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.app fn (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl))

#guard (SharedSourceChecksC711.raw env original).isNone
#guard (SharedSourceChecksC711.raw env floated).any GraphNormalize.supported

theorem floated_plain : Plain env [] floated := by
  change computed.isValue = false ∧ (True ∧ True) ∧
    (2 < 2 + env.locals.length ∧
      (directInput [false,true] (.field (.var 1) 0) = true ∨
        (tailInput [false,true] (.field (.var 1) 0) = false ∧ Plain env [false,true] (.field (.var 1) 0))))
  exact ⟨rfl,⟨True.intro,True.intro⟩,by decide,.inl rfl⟩

theorem actual_original_returns : ∃ scheme, Impl.infer env original = .ok scheme := by
  have chosen : ExtendedRewrite.Plan env.locals.length original floated := by
    rw [← floats_exactly]
    exact .original .float
  apply complete_planned_lambda env originalBody floated _ chosen floated_plain original_typed
  intro packet ready empty
  have observed : SharedSourceChecksC711.raw env floated =
      some ⟨bodyWidth env floated,packet.bounds,packet.body⟩ := by
    simp [SharedSourceChecksC711.raw,ready,empty]
  have checked : (SharedSourceChecksC711.raw env floated).any GraphNormalize.supported = true := rfl
  rw [observed] at checked
  exact checked

#print axioms complete_planned_lambda
#print axioms original_typed
#print axioms actual_original_returns

end Yulang.Goal.GraphPlannedRuntimeC712
