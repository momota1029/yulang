import Yulang.GeneralDeclarativeI65I74G20ExactCrossingRows534

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72.NestedInvariant440
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals (ContextWellFormed)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open CommonNominalFullCarrier (Subtype)

structure OriginalFinitePath {s q d t} (read : DirectEndpointRead s q d t) where
  outer : Nat
  inner : Nat
  keys : List Nat
  p : Parameter
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  outerMode : s.modes[outer]? = some [inv]
  prefixModes : UnaryUsedModes s.modes keys
  innerMode : s.modes[inner]? = some [p]
  innerUsed : validInner p
  nativeLeft : read.left.endpoint = pointWrap outer (wrapMany keys (nestedInner inner a b))
  nativeRight : read.right.endpoint = pointWrap outer (wrapMany keys (nestedInner inner c e))

structure OriginalWindowComparison {s q d t} {read : DirectEndpointRead s q d t}
    (route : OriginalFinitePath read) (rowTape : CrossingRows) : Prop where
  rows : checkCrossingRows s route.a route.b route.c route.e rowTape = true
  originalMeaning : ∀ m : Model, Fits s m →
    m.nativeSyntax read.arg.lower = some read.left.endpoint ∧
    m.nativeSyntax read.arg.upper = some read.right.endpoint ∧
    ContextWellFormed s.modes false read.left.endpoint ∧
    ContextWellFormed s.modes false read.right.endpoint ∧
    ContextDerives s.modes m.assignment false read.left.endpoint read.right.endpoint

/-- The local G20 source-to-certificate boundary. No source producer,
full raw visit inventory, or old candidate election is assumed from this fact. -/
def G20NativeEndpointGoal534 : Prop :=
  ∀ s q d t (read : DirectEndpointRead s q d t) (path : OriginalFinitePath read)
    (rows : CrossingRows),
    ExactCrossingRows s path.a path.b path.c path.e rows →
      acceptsEndpoints s q d t = true ∧ OriginalWindowComparison path rows

theorem original_native_endpoints_and_exact_rows_have_same_model_meaning534 :
    G20NativeEndpointGoal534 := by
  intro s q d t read path rowTape layers
  have verified := exact_crossing_rows_iff.mpr layers
  refine ⟨endpoint_tape_complete_for_direct_original_receipt read,verified,?_⟩
  intro m fit
  have left := fit.2 read.left (List.mem_of_getElem? read.leftAt)
  have right := fit.2 read.right (List.mem_of_getElem? read.rightAt)
  rw [read.directLeft] at left
  rw [read.directRight] at right
  refine ⟨left,right,?_⟩
  rw [path.nativeLeft,path.nativeRight]
  exact fitted_explicit_rows_validate_comparison_at_any_existing_used_depth verified
    path.prefixModes path.outerMode path.innerMode path.innerUsed m fit

end Yulang.G20OriginalEnd534
