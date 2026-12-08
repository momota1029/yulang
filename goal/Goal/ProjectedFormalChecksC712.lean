import Goal.GraphArrowDomainChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProjectedFormalChecksC712

abbrev env := CaseArgumentChecksC711.env
abbrev ambient : List Binding := .parameter .any::env.locals.map Binding.signature
abbrev functionType : MonoTy := .arrow .int .bool
def leaf (bad : Bool) : Expr := if bad then .lit .unit else .var 1

def supplied (deep bad : Bool) : Expr :=
  if deep then .record [(0,.record [(1,leaf bad)])] else .record [(0,leaf bad)]
def prepare (deep bad : Bool) : Expr :=
  .caseE (.lit .unit) [(.wildcard,supplied deep false),(.wildcard,supplied deep bad)]
def reader (deep : Bool) : Expr :=
  .lam (if deep then .field (.field (.var 0) 0) 1 else .field (.var 0) 0)
def term (deep bad : Bool) : Expr :=
  .lam (.letE (.app (reader deep) (prepare deep bad)) (.app (.var 0) (.lit (.int 3))))

def shape (deep : Bool) : MonoTy :=
  if deep then .record (.cons 0 (.record (.cons 1 functionType .nil)) .nil)
  else .record (.cons 0 functionType .nil)

private theorem supplied_typed (deep : Bool) : LocalTyping [] ambient (supplied deep false) (shape deep) := by
  have f : LocalTyping [] ambient (.var 1) functionType :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  cases deep
  · exact LocalTyping.record (.cons f .nil)
  · exact LocalTyping.record (.cons (LocalTyping.record (.cons f .nil)) .nil)

private theorem read_typed (deep : Bool) :
    LocalTyping [] ambient (reader deep) (Ty.arrow (p := .producer) (PolarView.demandView (shape deep)) functionType) := by
  let ctx : List Binding := .parameter (PolarView.demandView (shape deep)) :: ambient
  have found : LocalTyping [] ctx (.var 0) (shape deep) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees _))
  cases deep
  · exact LocalTyping.lam (LocalTyping.field found)
  · exact LocalTyping.lam (LocalTyping.field (LocalTyping.field found))

theorem independently_typed (deep : Bool) : Typing env (term deep false) (.arrow .any .bool) := by
  apply LocalTyping.lam
  have formed : LocalTyping [] ambient (prepare deep false) (shape deep) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,supplied deep false),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (supplied_typed deep)
        (ArmsTyping.cons (locals := []) rfl (supplied_typed deep) ArmsTyping.nil))
  have accepted : Accepts CastTable.empty (shape deep) (PolarView.demandView (shape deep)) := by
    cases deep <;> exact (GroundCheck.accepts_iff _ _).mp rfl
  have moved : LocalTyping [] ambient (.app (reader deep) (prepare deep false)) functionType :=
    LocalTyping.app (read_typed deep) (LocalTyping.check formed accepted)
  have final : LocalTyping [] (.mono functionType::ambient) (.var 0) functionType :=
    LocalTyping.var rfl BindingTyping.mono
  exact LocalTyping.letMono moved (LocalTyping.app final
    (LocalTyping.check (LocalTyping.lit (value := .int 3)) ((GroundCheck.accepts_iff _ _).mp rfl)))

def raw (deep bad : Bool) := SharedSourceChecksC711.raw env (term deep bad)
def old (s : Scheme) : Bool := LexicalWitness.verifies s (LexicalWitness.proposeJoinedRecord s)

#guard (raw false false).any (fun s => !old s && LexicalWitness.checksJoinedRecord s)
#guard (raw true false).any (fun s => !old s && LexicalWitness.checksJoinedRecord s)
#guard !(raw false true).any LexicalWitness.checksJoinedRecord
#guard !(raw true true).any LexicalWitness.checksJoinedRecord
#guard match Impl.infer env (term false false) with | .ok _ => true | .error _ => false
#guard match Impl.infer env (term true false) with | .ok _ => true | .error _ => false

#print axioms independently_typed
#print axioms LexicalWitness.joined_record_instance

end Yulang.Goal.ProjectedFormalChecksC712
