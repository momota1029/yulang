import Yulang.OpenSolver
import Yulang.ConstraintNormalForm

/-!
# Erasing rows from existential constraints

A row term has only variables, empty and join. When every slot is free
to change, erase both its immediate row and all latent rows in its type.
This supplies a witness for the same atoms. No external target or fixed
environment is preserved by this construction.
-/
namespace Yulang.OpenGraph

open Inference SignedStructural
open ConstraintNormalForm (Atom All)
open StructuralRowResolution (mapRows subtype_map)

variable {m d : Nat} {K : Type}
local notation "M" => model d K
local notation "R" => Directed.Row d K

theorem row_empty (v : Fin m → Ty d K) (a : RowTerm (Fin m)) :
    a.eval M (assign (fun _ => []) v) = [] := by
  induction a with
  | var | empty => rfl
  | join _ _ l r =>
    rw [RowTerm.eval, l, r]
    rfl

private def withoutRows (ρ : Fin m → Comp M) (i : Fin m) : Ty d K :=
  mapRows (fun _ => []) (ρ i).1

private theorem erase_value (ρ : Fin m → Comp M) (a : TyTerm (Fin m)) :
    a.eval M (assign (fun _ => []) (withoutRows ρ)) =
      mapRows (fun _ => ([] : R)) (a.eval M ρ) := by
  induction a <;> simp only [TyTerm.eval, row_empty, *] <;> rfl

theorem erase_rows (as : List (Atom (Fin m))) (ρ : Fin m → Comp M) (ok : All M ρ as) :
    ∃ v : Fin m → Ty d K, All M (assign (fun _ => []) v) as := by
  refine ⟨withoutRows ρ, ?_⟩
  intro atom mem
  cases atom with
  | tyLe a b =>
    have h : Subtype (a.eval M ρ) (b.eval M ρ) := ok _ mem
    rw [Atom.Holds, erase_value, erase_value]
    exact subtype_map (fun _ => ([] : R)) (leB := RowLe) (fun _ => row_refl _) h
  | rowLe a b =>
    rw [Atom.Holds, row_empty, row_empty]
    exact row_refl _

end Yulang.OpenGraph
