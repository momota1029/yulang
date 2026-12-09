import Goal.GraphStructuralChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphFreeDemandChecksC712

open GraphStructuralChecksC712

def withArgument (arg : Expr) : Expr := .lam (.app (.lam (.var 1)) arg)
def computed : Expr := .caseE (.lit .unit)
  [(.wildcard,.record []),(.wildcard,.lit (.bool true))]

theorem computed_source_typed : Typing env (withArgument computed) (.arrow .int .int) := by
  apply LocalTyping.lam
  have body : LocalTyping [] [.parameter .any,.parameter .int] (.var 1) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have l : LocalTyping [] [.parameter .int] (.record []) (.any : MonoTy) :=
    LocalTyping.subsume (LocalTyping.record .nil) (SubtypeWitness.check_sound _ _ rfl)
  have r : LocalTyping [] [.parameter .int] (.lit (.bool true)) (.any : MonoTy) :=
    LocalTyping.subsume (LocalTyping.lit (value := .bool true)) (SubtypeWitness.check_sound _ _ rfl)
  have used : LocalTyping [] [.parameter .int] computed (.any : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.record []),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl l (ArmsTyping.cons (locals := []) rfl r ArmsTyping.nil))
  exact LocalTyping.app (LocalTyping.lam body)
    (LocalTyping.check used (FunctionOrder.acceptsAny _ _))

#guard normalizedAnswer (withArgument (.lit .unit)) true
#guard normalizedAnswer (withArgument computed) true
#guard accepts (withArgument (.lit .unit))
#guard accepts (withArgument computed)

abbrev coupled : Scheme :=
  ⟨1,[.subtype (.param 0) .int,.accepts .bool (.param 0)],.param 0⟩

#guard (GraphFreeDemand.prune coupled).bounds.length = 2
#guard GraphNormalize.decision coupled == some false

theorem coupled_uninhabited : ¬ ∃ t, coupled.Instance t := by
  rintro ⟨_,a,coherent,written,_⟩
  have lower : Subtype (a .producer 0) .int := written (.subtype (.param 0) .int) (by simp [coupled])
  have only : Accepts CastTable.empty .bool (a .demand 0) :=
    written (.accepts .bool (.param 0)) (by simp [coupled])
  have intFits : Accepts CastTable.empty (.int : MonoTy) (.int : Demand) := (GroundCheck.accepts_iff _ _).mp rfl
  have seesInt := lower CastTable.empty .int intFits
  have onOutput : Probe.holdsAt CastTable.empty 0 (a .producer 0) .int :=
    seesInt 0 .int (Or.inl rfl)
  have forced := coherent 0 CastTable.empty 0 .int onOutput
  exact (only 0 .int forced).elim (by intro bad; cases bad) False.elim

def stat (expression : Expr) :=
  (SharedSourceChecksC711.raw env expression).map (fun s =>
    (s.parameters,s.bounds.length,(GraphNormalize.view s).map (fun r => r.bounds.length),
      (GraphNormalize.working s).map (fun r => r.bounds.length),GraphNormalize.decision s))

#eval [withArgument (.lit .unit),withArgument computed].map stat

#print axioms computed_source_typed
#print axioms coupled_uninhabited

end Yulang.Goal.GraphFreeDemandChecksC712
