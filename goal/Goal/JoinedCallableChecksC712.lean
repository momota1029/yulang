import Goal.JoinedProjectionChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinedCallableChecksC712

def env : Env := ⟨[],[]⟩
abbrev outputs : MonoTy := .any
abbrev leftFn : MonoTy := .arrow .any .bool
abbrev rightFn : MonoTy := .arrow .any .unit
abbrev structureType : RecordTy Empty .producer := .cons 0 leftFn (.cons 1 rightFn .nil)
abbrev row : MonoTy := .record structureType
abbrev need : Demand := PolarView.demandView row
abbrev outer : List Binding := [.parameter need]
abbrev inner : List Binding := .parameter .any::outer
def closure (label : Nat) : Expr := .lam (.app (.field (.var 1) label) (.var 0))
def choices : List (Pattern × Expr) :=
  [(.wildcard,closure 0),(.wildcard,closure 1)]
def choice : Expr := .caseE (.lit .unit) choices
def intermediate : Expr := .app (.lam (.var 0)) choice
def term : Expr := .lam (.letE intermediate (.record
    [(0,.app (.var 0) (.lit (.int 3))),(1,.app (.var 0) (.lit (.bool true)))]))

private theorem caller_typed (label : Nat) (out : MonoTy)
    (visible : CastExtension.fieldAt structureType label = some (.arrow .any out)) :
    LocalTyping [] outer (closure label) (.arrow .any out) := by
  have strong : LocalTyping [] inner (.var 1) row :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees row))
  have fn := LocalTyping.field (LocalTyping.subsume strong
    (RecordOrder.singletonProjection structureType label (.arrow .any out) visible))
  have arg : LocalTyping [] inner (.var 0) (.any : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  exact LocalTyping.lam (LocalTyping.app fn arg)

private theorem ontoAny (τ : MonoTy) : Subtype τ .any := by
  apply FunctionOrder.subtype_of_probes
  intro casts depth probe h
  cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

theorem independent_typed : Typing env term (.arrow need (.record (.cons 0 outputs (.cons 1 outputs .nil)))) := by
  
  have q0 := LocalTyping.subsume (caller_typed 0 .bool rfl) (FunctionOrder.arrow_result (ontoAny .bool) .any)
  have q1 := LocalTyping.subsume (caller_typed 1 .unit rfl) (FunctionOrder.arrow_result (ontoAny .unit) .any)
  have fn : LocalTyping [] outer choice (.arrow .any outputs : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp [choices])
      (.inl ⟨(.wildcard,closure 0),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl q0 (ArmsTyping.cons (locals := []) rfl q1 ArmsTyping.nil))
  let f : MonoTy := .arrow .any outputs
  let d : Demand := PolarView.demandView f
  have copyBody : LocalTyping [] (.parameter d::outer) (.var 0) f :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees f))
  have idTyped : LocalTyping [] outer (.lam (.var 0)) (Ty.arrow (p := .producer) d f) :=
    LocalTyping.lam copyBody
  have moved : LocalTyping [] outer intermediate f :=
    LocalTyping.app idTyped (LocalTyping.check fn ((GroundCheck.accepts_iff _ _).mp rfl))
  let ctx := .mono (.arrow .any outputs)::outer
  have g : LocalTyping [] ctx (.var 0) (.arrow .any outputs : MonoTy) :=
    LocalTyping.var rfl BindingTyping.mono
  have a := LocalTyping.app g (LocalTyping.check (LocalTyping.lit (value := .int 3))
    ((GroundCheck.accepts_iff _ _).mp rfl))
  have b := LocalTyping.app g (LocalTyping.check (LocalTyping.lit (value := .bool true))
    ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.lam (LocalTyping.letMono moved (LocalTyping.record (.cons a (.cons b .nil))))

#eval (SharedSourceChecksC711.raw env term).map (fun s => (s.parameters,s.bounds.length))
#print axioms independent_typed

def resultExists (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

def proposalAccepts (e : Expr) : Bool :=
  (SharedSourceChecksC711.raw env e).any LexicalWitness.checksJoinedCallable

#guard (SharedSourceChecksC711.raw env term).any (fun s =>
  s.parameters == 19 && s.bounds.length == 10 && LexicalWitness.checksJoinedCallable s)
#guard resultExists term

def identityApplied (arg : Expr) : Expr := .app (.lam (.var 0)) arg
def sharedBody (x y : Literal) : Expr :=
  .record [(0,.app (.var 0) (.lit x)),(1,.app (.var 0) (.lit y))]
def variant (branches : List (Pattern × Expr)) (first second : Literal) : Expr :=
  .lam (.letE (identityApplied (.caseE (.lit .unit) branches)) (sharedBody first second))

#guard resultExists (variant [(.wildcard,closure 1),(.wildcard,closure 0)] (.bool true) .unit)
#guard resultExists (variant [(.wildcard,closure 0),(.wildcard,closure 1),(.wildcard,closure 0)] .unit (.int 9))
#guard proposalAccepts (variant [(.wildcard,closure 0),(.wildcard,closure 1),(.wildcard,closure 0)] .unit (.int 9))

def mixedShape : Expr :=
  variant [(.wildcard,closure 0),(.wildcard,.record [])] (.int 1) (.bool true)

#guard !proposalAccepts mixedShape

/-- The successful public result must still satisfy the fixed source
judgment at every instance and cover every independently derivable
type of the *unmodified* source expression. -/
theorem actual_return_sound_and_covers (s : Scheme) (got : Impl.infer env term = .ok s) :
    ((∃ t, s.Instance t) ∧ ∀ t, s.Instance t → Typing env term t) ∧
      ∀ t, Typing env term t → ∃ u, s.Instance u ∧ Subtype u t :=
  ⟨Impl.implemented_returns_are_sound env term s got,
    ApplyPrincipal.returned_is_principal env term s got⟩

#print axioms independent_typed
#print axioms actual_return_sound_and_covers
#print axioms LexicalWitness.joined_callable_instance

end Yulang.Goal.JoinedCallableChecksC712
