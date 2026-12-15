import Yulang.StoredArrows

/-! The state of a shallow handler is stored separately from the
continuation it resumes. Reinstallation reconstructs the fields of
the same resolved layout. A field can itself be a product. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ArmState

open DictionaryParameters
open PartialEvaluation (Val Result Member)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationalTyping (Env Shape)
open FieldInference (Layout)

variable {n : Nat} {Key Atom α Tag : Type}

abbrev Slot (n : Nat) (Key Atom : Type) := (s : Shape) × Val n Key Atom s

def stage (L : Layout) (v : Val n Key Atom L.shape)
    (tail : List (Slot n Key Atom)) : List (Slot n Key Atom) :=
  match L with
  | .atom => ⟨.atom,v⟩ :: tail
  | .arrow a b => ⟨.arrow a.shape b.shape,v⟩ :: tail
  | .record _ fields => stage fields v tail
  | .pair a b => stage a v.1 (stage b v.2 tail)

def takeSlot (s : Shape) : List (Slot n Key Atom) →
    Option (Val n Key Atom s × List (Slot n Key Atom))
  | [] => none
  | ⟨t,v⟩ :: ys => if h : t = s then some (h ▸ v,ys) else none

def read (L : Layout) (xs : List (Slot n Key Atom)) :
    Option (Val n Key Atom L.shape × List (Slot n Key Atom)) :=
  match L with
  | .pair a b => do
    let (x,ys) ← read a xs
    let (y,zs) ← read b ys
    return ((x,y),zs)
  | .record _ fields => read fields xs
  | .atom => takeSlot .atom xs
  | .arrow a b => takeSlot (.arrow a.shape b.shape) xs

theorem restore (L : Layout) (v : Val n Key Atom L.shape) (tail : List (Slot n Key Atom)) :
    read L (stage L v tail) = some (v,tail) := by
  induction L generalizing tail with
  | atom | arrow => simp only [stage, read, takeSlot]; rfl
  | record _ _ ih => exact ih v tail
  | pair a b ia ib => rw [stage, read, ia]; simp only [Option.bind_eq_bind, Option.bind_some, ib]; rfl

variable [DecidableEq Key]

theorem reinstalled (F : StoredArrows.Family n Key Tag) (δ : Decls n Key Atom)
    (Γ : List Layout) (p : OperationPackets.Protocol Key Atom α)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    {s : Shape} (arms : (j : Tag) → StoredArrows.Arm F Γ α Atom s j)
    (c : CoreComp n Key) (inputs : EnvRel δ p Γ ctx σ env)
    (checked : StoredArrows.Checked F δ p ctx σ c arms)
    (i : Tag) (v : Val n Key Atom (F.layout i).shape)
    (typed : Member (p.eval σ.outer) (F.payload i) (F.layout i).shape v)
    (tail : List (Slot n Key Atom)) (depth k : Nat) :
    ∃ w, read (F.layout i) (stage (F.layout i) v tail) = some (w,tail) ∧
      RecursiveExecution.Prefix (p.eval σ.outer) c depth
        (StoredArrows.runArm F arms env k i w) :=
  ⟨v, restore _ _ _, RecursiveExecution.prefix_of_valid _ _ _
    (StoredArrows.arm_safe F δ p ctx σ c arms env inputs checked k i v typed)⟩

end Yulang.UnifiedInference.QualifiedExecution.ArmState
