import Goal.GraphRelayChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.HigherDemandChecksC712

def giver : Signature := ⟨0,.arrow .int .bool⟩
def consumer (wrapped : Bool) : Signature := ⟨0,
  .arrow (if wrapped then .record [(0,.arrow .int .bool)] else .arrow .int .bool) .unit⟩
def env (wrapped : Bool) : Env := ⟨[consumer wrapped,giver],[]⟩
abbrev ctx (wrapped : Bool) : List Binding :=
  .parameter .any::(env wrapped).locals.map Binding.signature

def callback : Expr := .lam (.app (.var 3) (.var 0))
def wrongCallback : Expr := .lam (.lit .unit)

def package (wrapped bad : Bool) : Expr :=
  if wrapped then
    if bad then .record [(0,wrongCallback),(0,callback)]
    else .record [(0,callback),(0,wrongCallback)]
  else if bad then wrongCallback else callback

def arg (wrapped bad : Bool) : Expr :=
  .caseE (.lit .unit) [(.wildcard,package wrapped false),(.wildcard,package wrapped bad)]

def term (wrapped bad : Bool) : Expr := .lam (.app (.var 1) (arg wrapped bad))

abbrev fnTy : MonoTy := .arrow .int .bool
def supplied (wrapped : Bool) : MonoTy :=
  if wrapped then .record (.cons 0 fnTy (.cons 0 (.arrow .any .unit) .nil)) else fnTy
def needed (wrapped : Bool) : Demand :=
  if wrapped then .record (.cons 0 (.arrow .int .bool) .nil) else .arrow .int .bool

theorem callback_typed (wrapped : Bool) : LocalTyping [] (ctx wrapped) callback fnTy := by
  apply LocalTyping.lam
  have read : LocalTyping [] (.parameter .int::ctx wrapped) (.var 3) fnTy :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have x : LocalTyping [] (.parameter .int::ctx wrapped) (.var 0) (.int : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  exact LocalTyping.app read x

theorem good_package_typed (wrapped : Bool) :
    LocalTyping [] (ctx wrapped) (package wrapped false) (supplied wrapped) := by
  cases wrapped
  · exact callback_typed false
  · exact LocalTyping.record (.cons (callback_typed true)
      (.cons (LocalTyping.lam (input := .any) (LocalTyping.lit (value := .unit))) .nil))

theorem argument_typed (wrapped : Bool) :
    LocalTyping [] (ctx wrapped) (arg wrapped false) (supplied wrapped) :=
  LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
    (.inl ⟨(.wildcard,package wrapped false),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := []) rfl (good_package_typed wrapped)
      (ArmsTyping.cons (locals := []) rfl (good_package_typed wrapped) ArmsTyping.nil))

theorem original_term_typed (wrapped : Bool) :
    Typing (env wrapped) (term wrapped false) (.arrow .any .unit) := by
  apply LocalTyping.lam
  have fn : LocalTyping [] (ctx wrapped) (.var 1) (Ty.arrow (p := .producer) (needed wrapped) .unit) := by
    cases wrapped
    · exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
    · exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have compatible : Accepts CastTable.empty (supplied wrapped) (needed wrapped) := by
    cases wrapped <;> exact (GroundCheck.accepts_iff _ _).mp rfl
  exact LocalTyping.app fn (LocalTyping.check (argument_typed wrapped) compatible)

def raw (wrapped bad : Bool) := SharedSourceChecksC711.raw (env wrapped) (term wrapped bad)
def decision (wrapped bad : Bool) := (raw wrapped bad).bind GraphNormalize.decision
def succeeds (wrapped bad : Bool) : Bool :=
  match Impl.infer (env wrapped) (term wrapped bad) with | .ok _ => true | .error _ => false

#guard decision false false == some true
#guard decision false true == some false
#guard decision true false == some true
#guard decision true true == some false
#guard succeeds false false
#guard !succeeds false true
#guard succeeds true false
#guard !succeeds true true

#eval [false,true].map (fun w => [false,true].map (fun b =>
  (raw w b).map (fun s => (s.parameters,s.bounds.length,GraphNormalize.decision s))))

#print axioms original_term_typed

end Yulang.Goal.HigherDemandChecksC712
