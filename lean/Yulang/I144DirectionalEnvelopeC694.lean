import Yulang.I144SingleRepresentativeObstructionC694
import Yulang.CommonDefault

/-! A directional envelope is not a valuation. It allows separate bounds for
opposite occurrences of an operation-local type variable, whose rows are pure. -/
namespace Yulang.I144.C694.Envelope
open C693.GenericFamily (Direction direction_refl)
open Core.PresenceGeneration (TyTerm RowTerm Comp)
open CommonEffectRequestGeneration (Computation)

def hull (positive : Bool) : TyTerm α → Closed
  | .var _ => if positive then .top else .bottom
  | .base k => .base k
  | .bottom => .bottom
  | .top => .top
  | .exactEmpty => .exactEmpty
  | .emptyRecord => .emptyRecord
  | .union a b => .union (hull positive a) (hull positive b)
  | .inter a b => .inter (hull positive a) (hull positive b)
  | .pair a b => .pair (hull positive a) (hull positive b)
  | .record tag a b => .record tag (hull positive a) (hull positive b)
  | .recordDefault tag a b => .recordDefault tag (hull positive a) (hull positive b)
  | .required tag a => .required tag (hull positive a)
  | .variant tag a => .variant tag (hull positive a)
  | .arrow a _ b _ => .arrow (hull (!positive) a) .empty (hull positive b) .empty

theorem empty_join : Common.rowJoin Common.rowEmpty Common.rowEmpty = Common.rowEmpty := by
  funext site
  apply propext
  exact ⟨fun h => h.elim id id,Or.inl⟩

theorem arrow_rows_are_empty (r : RowTerm α) (v : α → Computation)
    (rows : ∀ x, (v x).2 = Common.rowEmpty) :
    r.eval Common.model v = Common.rowEmpty := by
  induction r with
  | var x => exact rows x
  | empty => rfl
  | join a b ha hb =>
    change Common.rowJoin (a.eval Common.model v) (b.eval Common.model v) = Common.rowEmpty
    rw [ha,hb]
    exact empty_join

theorem direction_hull (t : TyTerm α) (v : α → Computation)
    (rows : ∀ x, (v x).2 = Common.rowEmpty) (positive : Bool) :
    Direction positive (t.eval Common.model v) (eval (hull positive t)) := by
  induction t generalizing positive with
  | var x =>
    cases positive
    · exact CommonEffectTypeNormalisation.bottom_subtype _
    · exact CommonEffectTypeNormalisation.subtype_top _
  | base | bottom | top | emptyRecord | exactEmpty => exact direction_refl _ _
  | union a b ha hb =>
    have l := ha positive
    have r := hb positive
    cases positive <;> exact Common.common_union_mono l r
  | inter a b ha hb =>
    have l := ha positive
    have r := hb positive
    cases positive <;> exact Common.common_inter_mono l r
  | pair a b ha hb =>
    have l := ha positive
    have r := hb positive
    cases positive <;> exact (Common.common_pair_iff _ _ _ _).mpr ⟨l,r⟩
  | record tag a b ha hb =>
    have l := ha positive
    have r := hb positive
    cases positive <;> exact Common.common_record_mono _ l r
  | recordDefault tag a b ha hb =>
    have l := ha positive
    have r := hb positive
    cases positive <;> exact Common.common_default_mono _ l r
  | required tag a ha =>
    have l := ha positive
    cases positive <;> exact field_covariant _ _ _ l
  | variant tag a ha =>
    have l := ha positive
    cases positive <;> exact (Common.common_variant_iff _ _ _).mpr l
  | arrow a ar b br ha hb =>
    have l := ha (!positive)
    have r := hb positive
    unfold hull
    simp only [eval,TyTerm.eval,arrow_rows_are_empty ar v rows,arrow_rows_are_empty br v rows]
    cases positive <;> exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨l,Common.rowLe_refl _,r,Common.rowLe_refl _⟩

end Yulang.I144.C694.Envelope
