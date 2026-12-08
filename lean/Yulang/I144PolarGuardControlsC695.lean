import Yulang.I144PolarShortcutC695
import Yulang.I144TargetGuardControlsC695

namespace Yulang.I144.C695.StructuralTarget.Controls
open C694 (Closed eval)
open C694.ProductCover (evalAt)

def innerMixed : Closed :=
  NestedFinite.arrowExpr (.pair (.variant 0 .top) (NestedFinite.arrowExpr .bottom))

def negativeJoin : Closed := NestedFinite.arrowExpr (.union innerMixed .bottom)
def negativeMeet : Closed := NestedFinite.arrowExpr (.inter innerMixed .top)
def positiveMeet : Closed := NestedFinite.arrowExpr (NestedFinite.arrowExpr
  (.pair (.inter (.variant 0 .top) .top) (NestedFinite.arrowExpr .bottom)))

theorem negative_join_all (l : Fin 1 → Common.Ty) :
    Common.Subtype (evalAt source l) (eval negativeJoin) := by
  refine Common.subtype_trans (all_wide l) ?_
  apply (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨(Common.common_union_is_join _ _ _).mpr
    ⟨Common.subtype_refl _,CommonEffectTypeNormalisation.bottom_subtype _⟩,
      Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩

theorem negative_join_shadow (row : Common.Row) :
    Shadow.obligation NestedFinite.decl authoredReadout (eval negativeJoin,row) :=
  negative_join_all

end Yulang.I144.C695.StructuralTarget.Controls
