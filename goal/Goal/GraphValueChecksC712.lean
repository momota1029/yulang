import Goal.ChecksC705
import Goal.GraphValueRuntimeC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphValueChecksC712

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open Lexical GraphValueRuntimeC712

abbrev env : Env := ⟨[],[]⟩
abbrev rhs : Expr := LexicalWitness.selfApplication
abbrev rhsScheme := LexicalWitness.selfScheme
abbrev body : Expr := .record [(0,.var 0),(1,.var 0)]
abbrev term : Expr := .letE rhs body

def selfDomain (head : AnnotationTy Empty) (output : MonoTy) : Demand :=
  .inter (head.toTy .demand) (PolarView.demandView (.arrow (head.toTy .demand) output))

theorem self_typed (head : AnnotationTy Empty) (output : MonoTy) :
    Typing env rhs (.arrow (selfDomain head output) output) := by
  apply LocalTyping.lam
  have readsFn : LocalTyping [] [.parameter (selfDomain head output)] (.var 0)
      (Ty.arrow (p := .producer) (head.toTy .demand) output) := by
    apply LocalTyping.var rfl
    apply BindingTyping.parameter
    intro c k q observed
    exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inr
      (PolarView.demandView_guarantees (.arrow (head.toTy .demand) output) c k q observed))
  have readsArg : LocalTyping [] [.parameter (selfDomain head output)] (.var 0)
      (head.toTy .demand) := by
    apply LocalTyping.var rfl
    apply BindingTyping.parameter
    intro c k q observed
    exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inl observed)
  exact LocalTyping.app readsFn readsArg

abbrev first : MonoTy := .arrow (selfDomain .int .bool) .bool
abbrev second : MonoTy := .arrow (selfDomain .bool .unit) .unit
abbrev desired : MonoTy := .record (.cons 0 first (.cons 1 second .nil))

theorem fresh_reads_are_independently_typed : Typing env term desired :=
  LocalTyping.letValue rfl (self_typed .int .bool) (LocalTyping.record
    (.cons (LocalTyping.var rfl (BindingTyping.poly (self_typed .int .bool)))
      (.cons (LocalTyping.var rfl (BindingTyping.poly (self_typed .bool .unit))) .nil)))

theorem actual_rhs : Impl.infer env rhs = .ok rhsScheme := by
  decide +kernel

abbrev emitted :=
  SharedMono.emitWith (n := BoundedValueLet.size env rhsScheme body) env
    (BoundedValueLet.bank env rhsScheme) (BoundedValueLet.reader rhsScheme) 0 0 body
def packet : Packet (BoundedValueLet.size env rhsScheme body) := emitted.getD ⟨.any,[],[]⟩

#guard (emitted.any (fun p => p.bounds.length == 2 && p.needs.isEmpty))
theorem emitted_bare_reads : EmitCondition env rhsScheme body :=
  ⟨packet,rfl,Or.inl rfl⟩

theorem actual_value_let_returns : ∃ out, Impl.infer env term = .ok out :=
  complete_bounded_value env rhs body rhsScheme rfl actual_rhs rfl emitted_bare_reads desired
    fresh_reads_are_independently_typed

theorem actual_value_let_covers_both : ∃ s u, Impl.infer env term = .ok s ∧ s.Instance u ∧ Subtype u desired := by
  obtain ⟨s,out⟩ := actual_value_let_returns
  obtain ⟨u,member,covers⟩ := ApplyPrincipal.returned_is_principal env term s out _ fresh_reads_are_independently_typed
  exact ⟨s,u,out,member,covers⟩

#print axioms fresh_reads_are_independently_typed
#print axioms actual_value_let_covers_both

def constantBody (v : Literal) : Expr := .lam (.lit v)
def caseValueUse (v : Literal) : Expr := .app (.var 0) (constantBody v)
def valueCaseArms : List (Pattern × Expr) :=
  [(.wildcard,caseValueUse .unit),(.wildcard,caseValueUse (.bool true))]
def valueCaseBody : Expr := .caseE (.lit .unit) valueCaseArms
def valueCase : Expr := .letE rhs valueCaseBody

theorem valueCase_typed : Typing env valueCase .any := by
  let ctx : List Binding := [.poly rhs []]
  have useUnit : LocalTyping [] ctx (caseValueUse .unit) (.unit : MonoTy) :=
    LocalTyping.app (LocalTyping.var rfl (BindingTyping.poly (self_typed .any .unit)))
      (LocalTyping.check (LocalTyping.lam (LocalTyping.lit (value := .unit)))
        ((GroundCheck.accepts_iff (.arrow .any .unit) (selfDomain .any .unit)).mp rfl))
  have useBool : LocalTyping [] ctx (caseValueUse (.bool true)) (.bool : MonoTy) :=
    LocalTyping.app (LocalTyping.var rfl (BindingTyping.poly (self_typed .any .bool)))
      (LocalTyping.check (LocalTyping.lam (LocalTyping.lit (value := .bool true)))
        ((GroundCheck.accepts_iff (.arrow .any .bool) (selfDomain .any .bool)).mp rfl))
  have joined : LocalTyping [] ctx valueCaseBody (.any : MonoTy) := by
    apply LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp [valueCaseArms])
    · exact Or.inl ⟨(.wildcard,caseValueUse .unit),List.mem_cons_self,rfl⟩
    · exact ArmsTyping.cons (locals := []) rfl (LocalTyping.subsume useUnit (SubtypeWitness.check_sound _ _ rfl))
        (ArmsTyping.cons (locals := []) rfl (LocalTyping.subsume useBool (SubtypeWitness.check_sound _ _ rfl))
          ArmsTyping.nil)
  exact LocalTyping.letValue rfl (self_typed .any .unit) joined

theorem actual_value_case_returns : ∃ s, Impl.infer env valueCase = .ok s := by
  exact Impl.complete_infer _ _ _ valueCase_typed

theorem actual_value_case_principal :
    ∃ s, Impl.infer env valueCase = .ok s ∧
      ∀ t, Typing env valueCase t → ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨s,actual⟩ := actual_value_case_returns
  exact ⟨s,actual,ApplyPrincipal.returned_is_principal _ _ _ actual⟩

#print axioms valueCase_typed
#print axioms actual_value_case_returns
#print axioms actual_value_case_principal

end Yulang.Goal.GraphValueChecksC712
