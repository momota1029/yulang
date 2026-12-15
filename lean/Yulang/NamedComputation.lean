import Yulang.UnifiedInference

/-! §4.2 and §5.5. A named parameter type denotes a value slot. Each
computation parameter has its own row, even when several value slots
have the same name. The result annotation names only the value component.
The expression already contains the resolved signed boundaries. -/
namespace Yulang.UnifiedInference.NamedComputation

open Directed OperationalTyping InfiniteOperationalCorrespondence
open Inference (CompTerm Comp extend)
open RecursiveEffects (Scheme SchemeEnv Formula)

variable {n : Nat} {Key Atom Name : Type} {Γ : List Shape} {s : Shape}

-- Position indices, never the spelling of the type, identify the input rows.
def arguments (start : Nat) : List Name → List (CompTerm (Name ⊕ Nat))
  | [] => []
  | name :: more => ⟨.var (.inl name), .var (.inr start)⟩ :: arguments (start+1) more

variable (ρ : Name ⊕ Nat → CoreComp n Key)

def bindings (start : Nat) : List Name → List (CoreBinding n Key)
  | [] => []
  | name :: more =>
    .mono ((ρ (.inl name)).1, (ρ (.inr start)).2) :: bindings (start+1) more

theorem parameters (start : Nat) (names : List Name) :
    RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ((arguments start names).map Scheme.mono) (bindings ρ start names) := by
  induction names generalizing start with
  | nil => exact RecursiveEffects.EnvRel.nil _ _ _ _
  | cons name more ih => exact (ih (start+1)).mono ⟨.var (.inl name), .var (.inr start)⟩

variable [DecidableEq Key] (names : List Name) (result : Name)
    (body : Block n Key Atom Γ s)

def infer : Scheme Key (Fin n) (Name ⊕ Nat) :=
  let raw := UnifiedInference.infer ((arguments 0 names).map Scheme.mono) body
  let target : CompTerm (Option (Name ⊕ Nat)) := ⟨.var (some (.inl result)), .var none⟩
  .and (specialize (raw.rename (Option.map some)) target) (.tyLe target.ty (.var none))

theorem exact_instance (out : CoreComp n Key) :
    Instance (infer names result body) ρ out ↔
      body.Typing (bindings ρ 0 names) ((ρ (.inl result)).1, out.2) ∧
      StructuralBase.Subtype InfiniteRowHygiene.Included (ρ (.inl result)).1 out.1 := by
  unfold infer Instance
  simp only [Formula.Holds]
  refine and_congr ?_ Iff.rfl
  erw [specialize_exact]
  unfold Instance
  erw [Formula.holds_rename]
  have same : extend (m := Model n Key) (extend ρ out)
      ((⟨.var (some (.inl result)), .var none⟩ : CompTerm (Option (Name ⊕ Nat))).eval
        (Model n Key) (extend ρ out)) ∘ Option.map some =
      extend ρ ((ρ (.inl result)).1, out.2) := by
    funext i
    cases i <;> rfl
  rw [same]
  have exactBody := infer_exact _ body ρ ((ρ (.inl result)).1, out.2) _ (parameters ρ 0 names)
  unfold Instance at exactBody
  exact exactBody

theorem sound (out : CoreComp n Key) (runtime : Env (Tree n Key Atom) Γ) (depth : Nat)
    (ok : Instance (infer names result body) ρ out)
    (env : Environment (bindings ρ 0 names) runtime) :
    SafePrefix out depth (eval runtime (code body)) := by
  obtain ⟨typed, le⟩ := (exact_instance ρ names result body out).mp ok
  have safe := UnifiedInference.sound _ body ρ ((ρ (.inl result)).1, out.2) runtime depth
    ((infer_exact _ body _ _ _ (parameters ρ 0 names)).mpr typed)
    ⟨_,parameters ρ 0 names,env⟩
  generalize eval runtime (code body) = tree at *
  induction depth generalizing tree with
  | zero => trivial
  | succ depth ih =>
    cases tree with
    | pure v => exact subtype_interpretation le s v safe
    | request mark payload resume => exact ⟨safe.1, fun v => ih _ (safe.2 v)⟩

end Yulang.UnifiedInference.NamedComputation
