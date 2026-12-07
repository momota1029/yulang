import Yulang.I143BaseUnionCode689

/-! Reify the unanchored component witness into finite closed type
syntax, including distinct primitive unions. The chosen witness is
for demonstrating feasibility; the principal pending model remains the
full model relation rather than a solved assignment. -/
namespace Yulang.I143.C689.FiniteUnionWitness
open Yulang.I143.C687
open FamilyObligations (Plan obligations)
open FamilyComponents (labels)
open FamilyNormal (edges requirements bound IDs)
open Yulang.Inference (Base)
open Common (Ty Equivalent)

def collect (e : List (FamilyComponents.Edge n)) (xs : List (Fin n × Base)) (i : Fin n) : List Base :=
  xs.filterMap fun x => if labels e x.1 = labels e i then some x.2 else none

theorem join_matches (e : List (FamilyComponents.Edge n)) (xs : List (Fin n × Base)) (i : Fin n) :
    FamilyNormal.joinAt e xs i = BaseUnionOrder.ty (collect e xs i) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : labels e x.1 = labels e i <;>
      simp [FamilyNormal.joinAt,collect,h,BaseUnionOrder.ty] at ih ⊢ <;> rw [ih]

def reify (p : Plan n) (i : Fin n) : BaseUnionCode.Mask :=
  BaseUnionCode.mask (collect (edges p) (requirements p) i)

def valuation (p : Plan n) (i : Fin n) : Ty := (reify p i).ty

theorem equivalent_to_bound (p : Plan n) (i : Fin n) : Equivalent (valuation p i) (bound p i) := by
  rw [bound,join_matches]
  exact BaseUnionCode.canonical_semantic _

theorem coupled_same_type (p : Plan n) (i j : Fin n)
    (same : labels (edges p) i = labels (edges p) j) :
    reify p i = reify p j := by
  simp only [reify,collect,same]

theorem reified_witness (p : Plan n) (allowed : IDs p) : obligations (valuation p) p := by
  refine (FamilyNormal.models p _).mpr ⟨allowed,?_,fun i => (equivalent_to_bound p i).2⟩
  intro i j same
  have eq : valuation p i = valuation p j := congrArg BaseUnionCode.Mask.ty (coupled_same_type p i j same)
  rw [eq]
  exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def groundTerm (p : Plan n) (i : Fin n) : Core.PresenceGeneration.TyTerm Empty :=
  (reify p i).term

theorem ground_eval (p : Plan n) (i : Fin n) :
    (groundTerm p i).eval Common.model Empty.elim = valuation p i :=
  BaseUnionOrder.eval_term (reify p i).items

end Yulang.I143.C689.FiniteUnionWitness
