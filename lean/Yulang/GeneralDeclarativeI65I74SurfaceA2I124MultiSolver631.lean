import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiCore631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.Inference

/-- This stage admits ordinary value kind only. It does not pass through
row, native, signed, invariant interval or unused positions. -/
inductive PositionKind where
  | ordinaryValue
  deriving DecidableEq, Repr

structure SourceEquality (m : Nat) where
  position : Nat
  actualSite : Site
  actual : Fin m
  demanded : Fin m
  kind : PositionKind
  deriving DecidableEq, Repr

structure SignedPosition (m : Nat) where
  position : Nat
  origin : Site
  kind : PositionKind
  source : Fin m
  target : Fin m
  deriving DecidableEq, Repr

def inequalities {m : Nat} (xs : List (SourceEquality m)) : List (SignedPosition m) :=
  xs.flatMap fun x => [⟨x.position,x.actualSite,x.kind,x.actual,x.demanded⟩,
    ⟨x.position,x.actualSite,x.kind,x.demanded,x.actual⟩]

def compileInputs {m : Nat} (xs : List (SourceEquality m)) : TypeConstraintGraph.Problem m :=
  (inequalities xs).map fun s => (.var s.source,.var s.target)

/-- No caller supplies an applicable model. This is the independent
meaning of written ordinary equalities, indexed by their source positions. -/
def AuthoredInputsHold {m : Nat} (xs : List (SourceEquality m))
    (values : Fin m → TypeConstraintInference.Value Unit) : Prop :=
  let M := RegularInferenceModel.model Unit () (fun _ _ => ()) (fun _ _ => True)
  ∀ x ∈ xs, M.subTy (values x.actual) (values x.demanded) ∧
    M.subTy (values x.demanded) (values x.actual)

def solveWrittenInputs {m : Nat} (xs : List (SourceEquality m)) :=
  TypeConstraintInference.infer () (fun _ _ : Unit => ()) (fun _ _ : Unit => true)
    (fun _ : Fin m => ()) (compileInputs xs)

/-- Fixed stage-2 solver proposition: model equivalence on exactly
the authored, ordinary value equalities, not on role election. -/
def ScopedWrittenPositionSolverI124 : Prop :=
  ∀ m (xs : List (SourceEquality m)) (values : Fin m → TypeConstraintInference.Value Unit),
    AuthoredInputsHold xs values ↔ (solveWrittenInputs xs).Models (fun _ _ => True) values

theorem compiler_keeps_positions {m : Nat} (xs : List (SourceEquality m))
    (x : SourceEquality m) (h : x ∈ xs) :
    (⟨x.position,x.actualSite,x.kind,x.actual,x.demanded⟩ : SignedPosition m) ∈ inequalities xs ∧
    (⟨x.position,x.actualSite,x.kind,x.demanded,x.actual⟩ : SignedPosition m) ∈ inequalities xs := by
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨x,h,by simp⟩

theorem solver_compile_supported {m : Nat} (xs : List (SourceEquality m)) :
    TypeConstraintInference.supported (compileInputs xs) = true := by
  have hh : TypeConstraintGraph.splitProblem (compileInputs xs) = some (compileInputs xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ee : compileInputs (x::xs) =
          (.var x.actual,.var x.demanded)::(.var x.demanded,.var x.actual)::compileInputs xs := rfl
      rw [ee,TypeConstraintGraph.splitProblem,TypeConstraintGraph.splitProblem,ih]
      simp [TypeConstraintGraph.splitInequality,TypeConstraintGraph.rigid,TypeConstraintGraph.appendSome]
  simp [TypeConstraintInference.supported,hh]

theorem compiled_inputs_equivalent {m : Nat} (xs : List (SourceEquality m))
    (values : Fin m → TypeConstraintInference.Value Unit) :
    AuthoredInputsHold xs values ↔
      TypeConstraintGraph.Holds (RegularInferenceModel.model Unit () (fun _ _ => ())
        (fun _ _ => True)) (fun _ => ()) values (compileInputs xs) := by
  induction xs with
  | nil => simp [AuthoredInputsHold,compileInputs,inequalities,TypeConstraintGraph.Holds]
  | cons x xs ih =>
    have ee : compileInputs (x::xs) =
        (.var x.actual,.var x.demanded)::(.var x.demanded,.var x.actual)::compileInputs xs := rfl
    rw [ee]
    unfold TypeConstraintGraph.Holds at ih ⊢
    simp only [List.mem_cons,forall_eq_or_imp,TypeConstraintGraph.evaluate]
    simp only [TypeConstraintGraph.evaluate] at ih
    rw [← ih]
    simp [AuthoredInputsHold,and_assoc]
    rfl

/-- For every regular valuation, the inferred scheme represents exactly the
models of the independent source-position equations, by §10.23. Both
soundness and preservation of every regular source model are explicit. -/
theorem written_position_solver_holds631 : ScopedWrittenPositionSolverI124 := by
  intro m xs values
  exact (compiled_inputs_equivalent xs values).trans
    (TypeConstraintInference.infer_models_exact () (fun _ _ : Unit => ())
      (fun _ _ => true) (fun _ _ => True) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => by simp) (fun _ => ()) (compileInputs xs)
      (solver_compile_supported xs) values)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
