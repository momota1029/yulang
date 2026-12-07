import Yulang.I143PairTreeExtrema678

/-! Fixed-row arrow joins preserve the shared assignment. Domains are met
and results joined. The extrema need not occur at the same input. -/
namespace Yulang.I143.C679.ArrowJoin
open Common (Ty Row Subtype Equivalent arrow)
open Yulang.I143.C678.PairTreeExtrema (imageJoin)
open CommonEffectTypeNormalisation (inter_upper_iff)

universe u
variable {ι : Type u}

def meet (f : ι → Ty) (first : ι) : List ι → Ty
  | [] => f first
  | i :: rest => .inter (f first) (meet f i rest)

theorem le_meet (f : ι → Ty) (first : ι) (more : List ι) (a : Ty) :
    Subtype a (meet f first more) ↔ ∀ i ∈ first :: more, Subtype a (f i) := by
  induction more generalizing first with
  | nil => simp [meet]
  | cons i more ih =>
    simp only [meet,inter_upper_iff,ih,List.mem_cons,forall_eq_or_imp]

theorem meet_min (f : ι → Ty) (first : ι) (more : List ι) (w : ι)
    (there : w ∈ first :: more) (least : ∀ i, Subtype (f w) (f i)) :
    Equivalent (meet f first more) (f w) :=
  ⟨(le_meet _ _ _ _).mp (Common.subtype_refl _) w there,
    (le_meet _ _ _ _).mpr (fun i _ => least i)⟩

theorem arrow_mono {a a' b b' : Ty} (r s : Row)
    (input : Subtype a' a) (result : Subtype b b') :
    Subtype (arrow a r b s) (arrow a' r b' s) :=
  (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨input,Common.rowLe_refl _,result,Common.rowLe_refl _⟩

theorem join (f g : ι → Ty) (r s : Row) (first : ι) (more : List ι) :
    Equivalent (imageJoin (fun i => arrow (f i) r (g i) s) first more)
      (arrow (meet f first more) r (imageJoin g first more) s) := by
  induction more generalizing first with
  | nil => exact Common.equivalent_refl _
  | cons i more ih =>
    have each := ih i
    have combined :=
      CommonCanonicalShapes.arrow_union_group (f first) (meet f i more) (g first) (imageJoin g i more) r s
    exact ⟨Common.subtype_trans (Common.common_union_mono (Common.subtype_refl _) each.1) combined.1,
      Common.subtype_trans combined.2 (Common.common_union_mono (Common.subtype_refl _) each.2)⟩

end Yulang.I143.C679.ArrowJoin
