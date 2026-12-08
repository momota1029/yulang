import Goal.ChecksC706

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ChecksC707

open ChecksC706

def idExpr : Expr := .lam (.var 0)
abbrev idScheme : Scheme := ⟨1,[],.arrow (.param 0) (.param 0)⟩
abbrev idApplied (l : Literal) : Scheme :=
  Apply.packet idScheme (Impl.literalScheme l) (.param 0) (.param 0)
def knownId (l : Literal) : Expr := .app idExpr (.lit l)
def readUnit : Expr := .letE (knownId .unit) (.var 0)
def readPair : Expr := .letE (knownId (.bool true)) (.record [(4,.var 0),(5,.var 0)])
def readArm : Expr := .caseE (knownId (.int 4)) [(.bind,.var 0)]
def appliedRead : Expr := .letE (knownId (.bool true)) (.app (.var 1) (.var 0))

#guard succeeds emptyEnv readUnit
#guard succeeds emptyEnv readPair
#guard succeeds emptyEnv readArm
#guard succeeds projectionCallEnv appliedRead
#guard !succeeds projectionCallEnv (.letE (knownId .unit) (.app (.var 1) (.var 0)))
#guard !succeeds emptyEnv (.letE (knownId .unit) (.var 1))
#guard succeeds emptyEnv (.field readPair 4)

abbrev unitResult : Scheme := ⟨2,[.accepts .unit (.param 0)],.param 0⟩
abbrev pairResult : Scheme := ⟨3,[.accepts .bool (.param 0)],
  .record (.cons 4 (.param 0) (.cons 5 (.param 0) .nil))⟩

theorem former_gap_now_returns :
    Impl.infer emptyEnv readUnit = .ok unitResult := by
  unfold readUnit
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem pair_uses_one_slot :
    Impl.infer emptyEnv readPair = .ok pairResult := by
  unfold readPair
  rw [Impl.infer_computed_let _ _ _ rfl,
    Impl.keepBase emptyEnv (knownId (.bool true)) (idApplied (.bool true)) rfl]
  rfl

theorem all_pair_instances_share_the_same_type (t : MonoTy)
    (instanceAt : pairResult.Instance t) :
    ∃ v, t = .record (.cons 4 v (.cons 5 v .nil)) := by
  obtain ⟨model,_,_,rfl⟩ := instanceAt
  exact ⟨model .producer 0,rfl⟩

theorem old_result_has_unit : unitResult.Instance .unit := by
  refine ⟨fun _ _ => .unit,?_,?_,rfl⟩
  · intro i casts n q has
    exact PolarView.demandView_guarantees (.unit : MonoTy) casts n q has
  · intro b mem
    change b ∈ [Bound.accepts .unit (.param 0)] at mem
    have exactBound := List.mem_singleton.mp mem
    subst b
    exact (GroundCheck.accepts_iff _ _).mp rfl


def useBoundValue : Expr := .letE LexicalWitness.selfApplication (.var 0)
def useBoundTwice : Expr :=
  .letE LexicalWitness.selfApplication (.record [(4,.var 0),(5,.var 0)])

abbrev polyPair : Records.Packet :=
  Records.extend 4 LexicalWitness.selfScheme (Records.extend 5 LexicalWitness.selfScheme Records.empty)

#guard succeeds emptyEnv useBoundValue
#guard succeeds emptyEnv useBoundTwice
#guard succeeds emptyEnv (.field useBoundTwice 5)
#guard !succeeds emptyEnv (.letE (.lam (.var 1)) (.var 0))
#guard !succeeds emptyEnv (.letE LexicalWitness.selfApplication (.var 1))

theorem guarded_value_now_returns :
    Impl.infer emptyEnv useBoundValue = .ok LexicalWitness.selfScheme := by
  unfold useBoundValue
  rw [Impl.infer_value_let _ _ _ rfl,Impl.keepBase emptyEnv LexicalWitness.selfApplication LexicalWitness.selfScheme rfl]
  rfl

theorem bounded_poly_pair_at_entry :
    Impl.infer emptyEnv useBoundTwice = .ok polyPair.scheme := by
  unfold useBoundTwice
  rw [Impl.infer_value_let _ _ _ rfl,Impl.keepBase emptyEnv LexicalWitness.selfApplication LexicalWitness.selfScheme rfl]
  rfl

private def secondAssignment (p : Polarity) (i : Fin 4) : Ty Empty p :=
  if i.val=0 then .bool else
  if i.val=1 then .unit else
  if i.val=2 then .arrow .bool .unit else .any

private theorem secondWitness :
    LexicalWitness.selfScheme.Instance (.arrow (.inter .bool (.arrow .bool .unit)) .unit) := by
  refine ⟨secondAssignment,?_,?_,rfl⟩
  · intro i casts n q ready
    by_cases a : i.val=0
    · simp [secondAssignment,a] at ready ⊢
      exact PolarView.demandView_guarantees (.bool : MonoTy) casts n q ready
    · by_cases b : i.val=1
      · simp [secondAssignment,b] at ready ⊢
        exact PolarView.demandView_guarantees (.unit : MonoTy) casts n q ready
      · by_cases c : i.val=2
        · simp [secondAssignment,c] at ready ⊢
          exact PolarView.demandView_guarantees (.arrow .bool .unit : MonoTy) casts n q ready
        · simp [secondAssignment,a,b,c] at ready ⊢
          exact Intro.anyCompatible i casts n q ready
  · intro b used
    change b ∈ [Bound.subtype (.param (2 : Fin 4)) (.arrow (.param 0) (.param 1))] at used
    have exactBound := List.mem_singleton.mp used
    subst b
    exact Order.subtype_refl (.arrow .bool .unit)

theorem separately_instantiated_bounded_reads :
    polyPair.scheme.Instance (.record (.cons 4 (.arrow (.inter .int (.arrow .int .bool)) .bool)
      (.cons 5 (.arrow (.inter .bool (.arrow .bool .unit)) .unit) .nil))) :=
  Records.extend_pack 4 LexicalWitness.selfScheme _ _ _ LexicalWitness.self_application_has_finite_instance
    (Records.extend_pack 5 LexicalWitness.selfScheme Records.empty _ .nil secondWitness Records.empty_has_model)

def capturedResult : Expr := .letE (knownId .unit) (.lam (.var 1))
def doubleScopedResult : Expr := .letE (knownId .unit) (.lam (.lam (.var 2)))
def capturedPoly : Expr := .letE LexicalWitness.selfApplication (.lam (.var 1))

abbrev capturedScheme : Scheme := ⟨2,[.accepts .unit (.param 0)],.arrow .any (.param 0)⟩

#guard succeeds emptyEnv capturedResult
#guard succeeds emptyEnv doubleScopedResult
#guard succeeds emptyEnv capturedPoly
#guard !succeeds emptyEnv (.letE (knownId .unit) (.lam (.var 2)))

theorem symbolic_value_crosses_lambda :
    Impl.infer emptyEnv capturedResult = .ok capturedScheme := by
  unfold capturedResult
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem capture_has_unit_codomain : capturedScheme.Instance (.arrow .any .unit) := by
  refine ⟨fun _ _ => .unit,?_,?_,rfl⟩
  · intro i casts n q seen
    exact PolarView.demandView_guarantees (.unit : MonoTy) casts n q seen
  · intro bound used
    change bound ∈ [Bound.accepts .unit (.param 0)] at used
    have eq := List.mem_singleton.mp used
    subst bound
    exact (GroundCheck.accepts_iff _ _).mp rfl

def tagEnv : Env := ⟨[],[⟨[[]]⟩]⟩
def tagOnly : Expr := .caseE (.ctor 0 0) [(.ctor 0 0 0,.lit .unit)]
def payloadEnv : Env :=
  ⟨[⟨0,.nominal 0⟩],[⟨[[.int,.bool],[.bool,.int]]⟩]⟩

def payloadBranches : Expr :=
  .caseE (.var 0)
    [(.ctor 0 0 2,.record [(6,.var 0),(7,.var 1)]),
     (.ctor 0 1 2,.record [(6,.var 1),(7,.var 0)])]

#guard succeeds tagEnv tagOnly
#guard succeeds payloadEnv payloadBranches
#guard succeeds payloadEnv (.field payloadBranches 6)
#guard succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 0 2,.var 0),(.wildcard,count)])
#guard !succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 0 2,.var 0)])
#guard !succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 0 1,.var 0),(.wildcard,count)])
#guard !succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 5 2,.var 0),(.wildcard,count)])
#guard succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 0 2,.var 2),(.wildcard,count)])
#guard !succeeds payloadEnv (.caseE (.var 0) [(.ctor 0 0 2,.var 3),(.ctor 0 1 2,.var 0)])

abbrev tagScheme := ClosedCase.join (Impl.literalScheme .unit) ClosedCase.initial

theorem tag_case_now_returns :
    Impl.infer tagEnv tagOnly = .ok tagScheme := by
  unfold tagOnly
  rw [Impl.infer_enum_case _ _ _ rfl rfl,Impl.keepBase tagEnv (.ctor 0 0)
    (MonomorphicCtor.schemeOf 0 []) rfl]
  change Impl.inferEnumArms tagEnv 0 [(.ctor 0 0 0,.lit .unit)] = .ok tagScheme
  rw [Impl.inferEnumArms]
  simp only [show ClosedCase.plan tagEnv 0 (.ctor 0 0 0) = some [] from rfl]
  rw [Impl.keepBase (ClosedCase.extend tagEnv []) (.lit .unit) (Impl.literalScheme .unit) rfl]
  rw [Impl.inferEnumArms]

theorem tag_case_union_instance : tagScheme.Instance (.union .unit .never) :=
  ClosedCase.pack _ _ _ _ ((Impl.literal_instance_iff _ _).mpr rfl) ClosedCase.initial_instance

def tagArms : List (Pattern × Expr) := [(.ctor 0 0 0,.lit .unit)]
def symbolicTagSource : Expr := .app idExpr (.ctor 0 0)
def symbolicTag : Expr := .caseE symbolicTagSource tagArms
abbrev symbolicTagSourceScheme : Scheme :=
  Apply.packet idScheme (MonomorphicCtor.schemeOf 0 []) (.param 0) (.param 0)
abbrev symbolicTagScheme := ClosedCase.attached 0 tagScheme symbolicTagSourceScheme

#guard succeeds tagEnv symbolicTag
#guard !succeeds tagEnv (.caseE (.app idExpr yes) tagArms)
#guard succeeds ⟨[bottomValue],[⟨[[]]⟩]⟩ (.caseE (.var 0) tagArms)

theorem enum_arm_packet : Impl.inferEnumArms tagEnv 0 tagArms = .ok tagScheme := by
  unfold tagArms
  rw [Impl.inferEnumArms]
  simp only [show ClosedCase.plan tagEnv 0 (.ctor 0 0 0) = some [] from rfl]
  rw [Impl.keepBase (ClosedCase.extend tagEnv []) (.lit .unit) (Impl.literalScheme .unit) rfl]
  rw [Impl.inferEnumArms]

theorem symbolic_tag_case_returns :
    Impl.infer tagEnv symbolicTag = .ok symbolicTagScheme := by
  unfold symbolicTag
  rw [Impl.infer_enum_case _ _ _ rfl rfl,
    Impl.keepBase tagEnv symbolicTagSource symbolicTagSourceScheme rfl]
  change Impl.enumSymbolic tagEnv tagArms symbolicTagSourceScheme
    (fun family => Impl.inferEnumArms tagEnv family tagArms) = .ok symbolicTagScheme
  simp only [Impl.enumSymbolic,show ClosedCase.firstFamily tagArms = some 0 from rfl,
    show ClosedCase.header tagEnv 0 tagArms = true from rfl,ite_true,enum_arm_packet]
  rfl

def lambdaSharesBoth : Expr :=
  .letE (knownId (.bool true)) (.lam (.record [(7,.var 1),(8,.var 0)]))

def lambdaCallsWithCapture : Expr :=
  .letE (knownId .unit) (.lam (.app (.var 0) (.var 1)))

def lambdaCheckedProjectionWithCapture : Expr :=
  .letE (knownId (.bool true)) (.lam (.record
    [(4,.var 1),(5,.app (.var 2) (.field (.var 0) 7))]))

abbrev sharedLambdaScheme : Scheme := ⟨3,[.accepts .bool (.param 0)],
  .arrow (.param 2) (.record (.cons 7 (.param 0) (.cons 8 (.param 2) .nil)))⟩

#guard succeeds emptyEnv lambdaSharesBoth
#guard succeeds emptyEnv lambdaCallsWithCapture
#guard succeeds projectionCallEnv lambdaCheckedProjectionWithCapture
#guard succeeds emptyEnv (.letE LexicalWitness.selfApplication (.lam (.app (.var 1) (.var 0))))
#guard !succeeds emptyEnv (.letE (knownId .unit) (.lam (.record
  [(7,.var 1),(7,.app count count)])))

theorem lambda_shares_original_and_new_slots :
    Impl.infer emptyEnv lambdaSharesBoth = .ok sharedLambdaScheme := by
  unfold lambdaSharesBoth
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase emptyEnv (knownId (.bool true)) (idApplied (.bool true)) rfl]
  rfl

private def mixedSlots (p : Polarity) (i : Fin 3) : Ty Empty p :=
  if i.val=0 then .bool else .int

theorem same_lambda_accepts_int_and_captures_bool :
    sharedLambdaScheme.Instance (.arrow .int (.record (.cons 7 .bool (.cons 8 .int .nil)))) := by
  refine ⟨mixedSlots,?_,?_,rfl⟩
  · intro i c k q seen
    by_cases which : i.val=0
    · simp [mixedSlots,which] at seen ⊢
      exact PolarView.demandView_guarantees (.bool : MonoTy) c k q seen
    · simp [mixedSlots,which] at seen ⊢
      exact PolarView.demandView_guarantees (.int : MonoTy) c k q seen
  · intro b mem
    change b ∈ [Bound.accepts .bool (.param 0)] at mem
    have eq := List.mem_singleton.mp mem
    subst b
    exact (GroundCheck.accepts_iff _ _).mp rfl

end Yulang.Goal.ChecksC707
