import Yulang.I144ResidualDecisionCoverageC690

/-! Eliminate only the truly local row of each polymorphic use.
The captured row crosses the whole boundary by identity, and remains
shared. The formula quantifies over arbitrary (not necessarily
finitely supported) rows and arbitrary index types. -/
namespace Yulang.I144.C690.FreshRowProjection
open Common (Row rowLe rowJoin rowEmpty)

def Deferred (cap : Row) (need upper : ι → Row) : Prop :=
  ∃ localRows : ι → Row, ∀ i, rowLe (need i) (localRows i) ∧
    rowLe (rowJoin cap (localRows i)) (upper i)

def Projected (cap : Row) (need upper : ι → Row) : Prop :=
  ∀ i, rowLe (rowJoin cap (need i)) (upper i)

theorem local_elimination_exact (cap : Row) (need upper : ι → Row) :
    Deferred cap need upper ↔ Projected cap need upper := by
  constructor
  · rintro ⟨localRows,h⟩ i p inside
    obtain ⟨source,readback⟩ := h i
    exact readback p (inside.elim Or.inl (fun fromNeed => Or.inr (source p fromNeed)))
  · intro model
    exact ⟨need,fun i => ⟨Common.rowLe_refl _,model i⟩⟩

def Shared (cap : Row) (need upper : ι → Row) : Prop :=
  ∃ localRow : Row, ∀ i, rowLe (need i) localRow ∧ rowLe (rowJoin cap localRow) (upper i)

theorem falsely_identified_rows_lose_a_model (cap a b : Row) (p : Common.Occurrence)
    (inA : a p) (notInB : ¬ b p) (notCaptured : ¬ cap p) :
    let need : Bool → Row := fun use => if use then a else b
    let upper : Bool → Row := fun use => rowJoin cap (need use)
    Deferred cap need upper ∧ ¬ Shared cap need upper := by
  intro need upper
  refine ⟨(local_elimination_exact _ _ _).mpr (fun _ => Common.rowLe_refl _),?_⟩
  rintro ⟨one,h⟩
  have inLocal := (h true).1 p inA
  have inOther : cap p ∨ b p := (h false).2 p (Or.inr inLocal)
  exact inOther.elim notCaptured notInB

end Yulang.I144.C690.FreshRowProjection
