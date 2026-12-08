import Goal.CaseArgumentChecksC711
import Goal.GraphCompletenessC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinedProjectionChecksC711

open CaseArgumentChecksC711 (env intReq intRow base)

def arms : List (Pattern × Expr) := [(.wildcard,.var 0),(.wildcard,.var 0)]
def merged : Expr := .caseE (.lit .unit) arms
def source : Expr := .lam (.app (.var 1) (.field merged 0))
theorem typed : Typing env source (.arrow intReq .bool) := by
  have fn : LocalTyping [] base (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have row : LocalTyping [] base (.var 0) intRow :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees intRow))
  have expected : LocalTyping [] base merged intRow :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp [arms])
      (.inl ⟨(.wildcard,.var 0),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl row
        (ArmsTyping.cons (locals := []) rfl row ArmsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app fn (LocalTyping.check (LocalTyping.field expected)
    ((GroundCheck.accepts_iff _ _).mp rfl)))

def success : Bool := match Impl.infer env source with | .ok _ => true | .error _ => false
#guard success
#guard (SharedSourceChecksC711.raw env source).any LexicalWitness.checksSplitProjection

def badArms : List (Pattern × Expr) :=
  [(.wildcard,.record [(0,.lit (.int 1))]),(.wildcard,.record [(0,.lit (.bool false))])]
def badSource : Expr := .lam (.app (.var 1) (.field (.caseE (.lit .unit) badArms) 0))
def bad : Bool := match Impl.infer env badSource with | .ok _ => true | .error _ => false
#guard !bad
#print axioms typed

end Yulang.Goal.JoinedProjectionChecksC711
