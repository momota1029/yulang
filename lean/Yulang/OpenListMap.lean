import Yulang.UnifiedInference

/-! §4.2 and §6.5. A parameter of type `list 'a` fixes the head used
for method selection. At each instance the whole sequence shares one
element type, including the input of the callback. This is the resolved
operation on the finite ordered layout, after dictionary selection.
The source of the list and the callback have already been evaluated. -/
namespace Yulang.UnifiedInference.OpenListMap

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open InfiniteRowHygiene (emptyRow)

variable {n : Nat} {Key Atom ι : Type} [DecidableEq Key] {a b s : Shape}

private theorem closed (e : Expr n Key Atom [] s) (c : CoreComp n Key) :
    Instance (infer (α := Empty) [] (.last e)) Empty.elim c ↔ CoreTyping [] (erase e) c :=
  infer_exact [] (.last e) Empty.elim c [] (RecursiveEffects.EnvRel.nil _ _ _ _)

variable (endValue : Atom) (fn : Expr n Key Atom [] (.arrow a b))
  (items : ι → Expr n Key Atom [] a) (xs : List ι)
  (center output : CoreType n Key) (latent : RecursiveRows.SetRow n Key)
  (callback : Instance (infer (α := Empty) [] (.last fn)) Empty.elim
    (.arrow center emptyRow output latent, emptyRow))
  (input : ∀ x ∈ xs, Instance (infer (α := Empty) [] (.last (items x))) Empty.elim
    (center, emptyRow))

def mapped : Expr n Key Atom [] (orderedShape (fun _ => b) xs) :=
  orderedMap (fun _ => b) endValue (fun x => .app fn (items x)) xs

include callback input in
theorem infer_map :
    Instance (infer (α := Empty) [] (.last (mapped endValue fn items xs))) Empty.elim
      (orderedType (fun _ => output) xs, latent) := by
  apply orderedMap_infer
  intro x hx
  apply (closed _ _).mpr
  apply RecursiveEffects.Typing.app (a := (center, emptyRow)) (b := (output, latent))
    (ef := emptyRow)
  · exact (closed _ _).mp callback
  · exact (closed _ _).mp (input x hx)
  · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩

include callback input in
theorem map_sound (depth : Nat) :
    SafePrefix (orderedType (fun _ => output) xs, latent) depth
      (eval Env.nil (mapped endValue fn items xs)) :=
  sound (α := Empty) [] _ Empty.elim _ Env.nil depth
    (infer_map endValue fn items xs center output latent callback input)
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩

end Yulang.UnifiedInference.OpenListMap
