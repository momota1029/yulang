import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LexicalWitness

open Lexical

-- The frozen type definitions do not need to change to compare closed types.
deriving instance DecidableEq for Ty, RecordTy

private def anyModel {n : Nat} : Assignment n := fun _ _ => .any

private def setFunction {n : Nat} (a : Assignment n) (key : Fin n)
    (fn : MonoTy) : Assignment n :=
  fun p i => if i = key then
    match p with
    | .producer => fn
    | .demand => .never
  else a p i

private theorem setFunction_compatible {n : Nat} (a : Assignment n) (key : Fin n)
    (fn : MonoTy) (compatible : Intro.Compatible a) : Intro.Compatible (setFunction a key fn) := by
  intro i casts k q held
  by_cases same : i = key
  · simp [setFunction, same]
    exact FunctionOrder.neverProbe casts k q
  · simp [setFunction, same] at held ⊢
    exact compatible i casts k q held

/-- One source-directed witness proposal: a variable required to be callable
is instantiated with that particular arrow. Its demand view can be bottom.
This is a witness construction, not a restriction on the represented models. -/
def step {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.param name) (.arrow input output) =>
    setFunction a name (.arrow (input.subst a) (output.subst a))
  | _ => a

private theorem step_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (step a b) := by
  unfold step
  split
  · exact setFunction_compatible _ _ _ good
  · exact good

private theorem passes_compatible {n : Nat} (bs : List (Bound (Fin n)))
    (a : Assignment n) (ok : Intro.Compatible a) :
    Intro.Compatible (bs.foldl step a) := by
  induction bs generalizing a with
  | nil => exact ok
  | cons b bs ih => exact ih _ (step_compatible a b ok)

/-- The finite pass is bounded by the number of generated source constraints.
The subsequent independent check is decisive only for the proposed assignment. -/
def proposal (scheme : Scheme) : Assignment scheme.parameters :=
  scheme.bounds.reverse.foldl step anyModel

def checks {n : Nat} (a : Assignment n) : Bound (Fin n) → Bool
  | .subtype p q => decide (p.subst a = q.subst a)
  | .accepts p d => Apply.checkDemand (p.subst a) (d.subst a)

theorem checks_sound {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (ok : checks a b = true) : Apply.Holds a b := by
  cases b with
  | subtype p q =>
    have eq : p.subst a = q.subst a := of_decide_eq_true ok
    rw [Apply.Holds, eq]
    exact Order.subtype_refl _
  | accepts p d => exact Apply.checkDemand_sound _ _ ok

def hasWitness (scheme : Scheme) : Bool := scheme.bounds.all (checks (proposal scheme))

theorem witnessed (scheme : Scheme) (ok : hasWitness scheme = true) :
    ∃ type, scheme.Instance type := by
  let a := proposal scheme
  refine ⟨scheme.body.subst a, a, passes_compatible _ _ Intro.anyCompatible, ?_, rfl⟩
  intro b mem
  have satisfied := checks_sound a b (List.all_eq_true.mp ok b mem)
  cases b <;> exact satisfied

/-- Standalone experimental entry for the lexical packet. The fixed Impl.infer
does not use it until coverage of its returned schemes is proved. A failed
witness proposal here does not prove the source is untypable. -/
def run (env : Env) (e : Expr) : Option Scheme :=
  match generate env e with
  | some scheme => if hasWitness scheme then some scheme else none
  | none => none

theorem run_sound (env : Env) (e : Expr) (scheme : Scheme)
    (ok : run env e = some scheme) :
    (∃ type, scheme.Instance type) ∧
      ∀ type, scheme.Instance type → Typing env e type := by
  unfold run at ok
  cases h : generate env e with
  | none => simp [h] at ok
  | some pack =>
    by_cases w : hasWitness pack = true
    · simp [h,w] at ok
      subst scheme
      exact ⟨witnessed _ w,fun type inst => generated_sound env e _ h type inst⟩
    · simp [h,w] at ok

private def emptyEnv : Env := ⟨[],[]⟩

def selfApplication : Expr := .lam (.app (.var 0) (.var 0))
def selfScheme : Scheme := ⟨4,
  [.subtype (.param 2) (.arrow (.param 0) (.param 1))],
  .arrow (.inter (.param 0) (.param 2)) (.param 1)⟩

/-- The AST goes through the same variable, lambda and call generator and
witness checker as all other accepted expressions. -/
theorem self_application_returns :
    run emptyEnv selfApplication = some selfScheme := rfl

private def selfModel (p : Polarity) (i : Fin 4) : Ty Empty p :=
  if i.val = 0 then .int
  else if i.val = 1 then .bool
  else if i.val = 2 then .arrow .int .bool
  else .any

private theorem mirrorInt (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.int : MonoTy)) :
    q.holdsAt casts k (.int : Demand) := by
  cases k <;> cases q <;> exact holds

private theorem mirrorBool (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.bool : MonoTy)) :
    q.holdsAt casts k (.bool : Demand) := by
  cases k <;> cases q <;> exact holds

private theorem mirrorArrow (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.arrow .int .bool : MonoTy)) :
    q.holdsAt casts k (.arrow .int .bool : Demand) := by
  cases k <;> cases q <;> try exact holds
  case zero.call a r => exact ⟨True.intro,mirrorBool casts 0 r holds.2⟩
  case succ.call k a r => exact ⟨fun p h => holds.1 p (mirrorInt CastTable.empty k p h),
    mirrorBool casts (k+1) r holds.2⟩

private theorem selfCompatible : Intro.Compatible selfModel := by
  intro i casts k q held
  by_cases x : i.val = 0
  · simp [selfModel,x] at held ⊢
    exact mirrorInt casts k q held
  · by_cases z : i.val = 1
    · simp [selfModel,z] at held ⊢
      exact mirrorBool casts k q held
    · by_cases f : i.val = 2
      · simp [selfModel,f] at held ⊢
        exact mirrorArrow casts k q held
      · simp [selfModel,x,z,f] at held ⊢
        exact Intro.anyCompatible i casts k q held

/-- The actually returned scheme has the same specified finite self-application
instance as the frozen declarative smoke test. -/
theorem self_application_has_finite_instance :
    selfScheme.Instance (.arrow (.inter .int (.arrow .int .bool)) .bool) := by
  refine ⟨selfModel,selfCompatible,?_,rfl⟩
  intro b used
  change b ∈ [Bound.subtype (Ty.param (2 : Fin 4))
       (Ty.arrow (p := .producer) (Ty.param 0) (Ty.param 1))] at used
  have equal := List.mem_singleton.mp used
  subst b
  exact Order.subtype_refl (.arrow .int .bool)

end Yulang.Goal.LexicalWitness
