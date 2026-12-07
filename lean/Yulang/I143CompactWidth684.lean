import Yulang.I143CompactProfile684

/-! Cardinality of a comparison roster, not a runtime bound. -/
namespace Yulang.I143.C684.CompactWidth
open C683 DualPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
variable {n : Nat} {α : Type}

def unique : List Nat → List Nat
  | [] => []
  | l::ls => l :: (unique ls).filter (fun k => k != l)

theorem membership (j : Nat) (ls : List Nat) : j ∈ unique ls ↔ j ∈ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases h : j = l <;> simp [unique,h,ih]

theorem distinct (ls : List Nat) : (unique ls).Nodup := by
  induction ls with
  | nil => simp [unique]
  | cons l ls ih =>
    apply List.nodup_cons.mpr
    refine ⟨by simp,?_⟩
    exact ih.filter _

theorem minimal_width (ls other : List Nat) (h : ∀ l ∈ ls, l ∈ other) :
    (unique ls).length ≤ other.length :=
  (distinct ls).length_le_of_subset (fun l hit => h l ((membership l ls).mp hit))

theorem equal_width (ls other : List Nat) (h : ∀ l, l ∈ ls ↔ l ∈ other) :
    (unique ls).length = (unique other).length := by
  apply Nat.le_antisymm
  · exact minimal_width ls _ (fun l hit => (membership l other).mpr ((h l).mp hit))
  · exact minimal_width other _ (fun l hit => (membership l ls).mpr ((h l).mpr hit))

def normalized (s : Layout n α) : Layout n α where
  keys opt := unique (s.keys opt)
  cells := s.cells
  coherent e ls l hm hc := s.coherent e ls l ((membership _ _).mp hm) ((membership _ _).mp hc)

theorem normalized_exact (s : Layout n α) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent ((s.env e).value ls) (((normalized s).env e).value ls) := by
  change Common.Equivalent
    (DualChannels.concrete (s.values e ls) (s.keys false) (s.keys true))
    (DualChannels.concrete (s.values e ls) ((normalized s).keys false) ((normalized s).keys true))
  apply CompactProfile.reindex _ _ s.keys (normalized s).keys (fun _ _ => (membership _ _).symm)
  intro _ _ _
  rfl

theorem existing_push_no_growth (s : Layout n α) (l : Nat) (f : UniversalPiece.Piece n α)
    (opt : Bool) (h : l ∈ s.keys opt) :
    ((normalized (s.push l f)).keys opt).length = ((normalized s).keys opt).length := by
  change (unique (l :: s.keys opt)).length = (unique (s.keys opt)).length
  apply equal_width
  intro j
  constructor
  · intro m
    exact (List.mem_cons.mp m).elim (fun eq => eq ▸ h) id
  · exact List.mem_cons_of_mem _

end Yulang.I143.C684.CompactWidth
