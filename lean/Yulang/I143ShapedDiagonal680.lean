import Yulang.I143OrderedArrowMeet680
import Yulang.CommonEffectFormula

/-! The repeated-axis residual is not equivalent to finite samples at
arbitrary target types. Once the upper bound exposes three literal
arrow heads, however, the universal comparison has an exact finite
certificate. All six rows in the exposed upper bound are retained. -/
namespace Yulang.I143.C680.ShapedDiagonal

open Common (Ty Row Subtype rowLe arrow)
open Yulang.I143.C679.NoFiniteProbes (edge)
open OrderedArrowMeet (atAxes envelope low high)
open CommonEffectTypeNormalisation (bottom_subtype subtype_top)

structure Target where
  deepestInput : Ty
  deepestOutput : Ty
  middleOutput : Ty
  finalOutput : Ty
  innerIn : Row
  innerOut : Row
  middleIn : Row
  middleOut : Row
  outerIn : Row
  outerOut : Row

def Target.ty (t : Target) : Ty :=
  arrow (arrow (arrow t.deepestInput t.innerIn t.deepestOutput t.innerOut)
    t.middleIn t.middleOutput t.middleOut) t.outerIn t.finalOutput t.outerOut

def Target.test (t : Target) (ri ro : Row) (r : Ty) : Prop :=
  Subtype t.deepestInput .bottom ∧ Subtype .top t.deepestOutput ∧
  Subtype t.middleOutput .bottom ∧ Subtype r t.finalOutput ∧
  rowLe t.outerIn ri ∧ rowLe ro t.outerOut ∧
  rowLe Common.rowEmpty t.middleIn ∧ rowLe t.middleOut Common.rowEmpty ∧ rowLe t.innerIn Common.rowEmpty

theorem pointwise (t : Target) (ri ro : Row) (r a b c : Ty) :
    Subtype (arrow (edge (edge a b) c) ri r ro) t.ty ↔
    Subtype t.deepestInput a ∧ Subtype b t.deepestOutput ∧
    Subtype t.middleOutput c ∧ Subtype r t.finalOutput ∧
    rowLe t.outerIn ri ∧ rowLe ro t.outerOut ∧
    rowLe Common.rowEmpty t.middleIn ∧ rowLe t.middleOut Common.rowEmpty ∧ rowLe t.innerIn Common.rowEmpty := by
  unfold Target.ty edge
  constructor
  · intro h
    have out := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h
    have mid := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp out.1
    have inn := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp mid.1
    exact ⟨inn.1,inn.2.2.1,mid.2.2.1,out.2.2.1,out.2.1,out.2.2.2,mid.2.1,mid.2.2.2,inn.2.1⟩
  · rintro ⟨p,q,d,z,oi,oo,mi,mo,ii⟩
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
          ⟨p,ii,q,Common.rowEmpty_le _⟩,mi,d,mo⟩,oi,z,oo⟩

theorem envelope_exact (t : Target) (ri ro : Row) (r : Ty) :
    Subtype (envelope ri ro r) t.ty ↔ t.test ri ro r :=
  pointwise t ri ro r .bottom .top .bottom

theorem universal (i j k : Fin n) (t : Target) (ri ro : Row) (r : Ty) :
    (∀ ls, Subtype (atAxes i j k ri ro r ls) t.ty) ↔ t.test ri ro r := by
  constructor
  · intro all
    have lo := (pointwise t ri ro r _ _ _).mp (all low)
    have hi := (pointwise t ri ro r _ _ _).mp (all (high j))
    have htop : Subtype .top t.deepestOutput := by simpa [high] using hi.2.1
    exact ⟨lo.1,htop,lo.2.2⟩
  · intro test ls
    exact Common.subtype_trans (OrderedArrowMeet.pointwise_bound i j k ri ro r ls)
      ((envelope_exact t ri ro r).mpr test)

/-- The same two sentinels work even when all axes are identical,
but only after observing the literal three-head target shape. -/
theorem two_sentinels (i j k : Fin n) (t : Target) (ri ro : Row) (r : Ty) :
    (Subtype (atAxes i j k ri ro r low) t.ty ∧
      Subtype (atAxes i j k ri ro r (high j)) t.ty) ↔
      (∀ ls, Subtype (atAxes i j k ri ro r ls) t.ty) := by
  constructor
  · rintro ⟨l,h⟩
    have lo := (pointwise t ri ro r _ _ _).mp l
    have hi := (pointwise t ri ro r _ _ _).mp h
    have htop : Subtype .top t.deepestOutput := by simpa [high] using hi.2.1
    exact (universal i j k t ri ro r).mpr ⟨lo.1,htop,lo.2.2⟩
  · exact fun all => ⟨all _,all _⟩


/-- Shape evidence is explicit. A finite intersection of such targets,
possibly with top as a neutral branch, still admits the same test.
There is intentionally no corresponding unsound reversal through unions. -/
inductive Upper where
  | top
  | shaped : Target → Upper
  | both : Upper → Upper → Upper

def Upper.ty : Upper → Ty
  | .top => .top
  | .shaped t => t.ty
  | .both l r => .inter l.ty r.ty

theorem Upper.universal (i j k : Fin n) (t : Upper) (ri ro : Row) (r : Ty) :
    (∀ ls, Subtype (atAxes i j k ri ro r ls) t.ty) ↔
      Subtype (envelope ri ro r) t.ty := by
  induction t with
  | top => exact iff_of_true (fun _ => subtype_top _) (subtype_top _)
  | shaped t =>
    exact (ShapedDiagonal.universal i j k t ri ro r).trans (envelope_exact t ri ro r).symm
  | both l t il it =>
    constructor
    · intro whole
      exact (CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mpr
        ⟨il.mp (fun ls => ((CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mp (whole ls)).1),
         it.mp (fun ls => ((CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mp (whole ls)).2)⟩
    · intro envelopeUp ls
      exact Common.subtype_trans (OrderedArrowMeet.pointwise_bound i j k ri ro r ls) envelopeUp

theorem Upper.two_sentinels (i j k : Fin n) (t : Upper) (ri ro : Row) (r : Ty) :
    (Subtype (atAxes i j k ri ro r low) t.ty ∧
      Subtype (atAxes i j k ri ro r (high j)) t.ty) ↔
      (∀ ls, Subtype (atAxes i j k ri ro r ls) t.ty) := by
  constructor
  · intro two
    induction t with
    | top => intro; exact subtype_top _
    | shaped => exact (ShapedDiagonal.two_sentinels i j k _ ri ro r).mp two
    | both l t il it =>
      have h0 := (CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mp two.1
      have h1 := (CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mp two.2
      intro ls
      exact (CommonEffectTypeNormalisation.inter_upper_iff _ _ _).mpr
        ⟨il ⟨h0.1,h1.1⟩ ls,it ⟨h0.2,h1.2⟩ ls⟩
  · exact fun all => ⟨all _,all _⟩

end Yulang.I143.C680.ShapedDiagonal
