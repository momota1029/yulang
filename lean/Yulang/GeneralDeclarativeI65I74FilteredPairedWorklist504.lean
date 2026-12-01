import Yulang.GeneralDeclarativeI65I74FilteredPairedTransitions504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open FiniteWorklist (Path reachable reachable_exact)

local instance : DecidableEq Expr := fun a b =>
  decidable_of_iff (eqExpr a b = true) (eq_expr a b)

def trimFilteredNext504 (allow : OriginProbeStep502 → Bool) (rows : List Equation)
    (start : Expr × Expr) (x : PairedOriginNode503 rows start) : List (PairedOriginNode503 rows start) :=
  (filteredPairedNext504 allow rows x.val).filterMap fun n =>
    if h : n ∈ pairedOriginForest503 rows start then some ⟨n,h⟩ else none

private theorem trim_filtered_next_exact504 (allow : OriginProbeStep502 → Bool)
    {rows : List Equation} {start : Expr × Expr} (x y : PairedOriginNode503 rows start) :
    y ∈ trimFilteredNext504 allow rows start x ↔ y.val ∈ filteredPairedNext504 allow rows x.val := by
  constructor
  · intro there
    obtain ⟨n,next,put⟩ := List.mem_filterMap.mp there
    by_cases inside : n ∈ pairedOriginForest503 rows start
    · simp only [dite_eq_left inside,Option.some.injEq] at put
      exact congrArg Subtype.val put ▸ next
    · simp [inside] at put
  · intro edge
    exact List.mem_filterMap.mpr ⟨y.val,edge,by simp [y.property]⟩

private theorem filtered_reaches_its_finite_product_graph504 (allow : OriginProbeStep502 → Bool)
    {rows : List Equation} {start mid finish : Expr × Expr}
    (prev : Path (pairedOriginNext503 rows) start mid)
    (path : Path (filteredPairedNext504 allow rows) mid finish) :
    Path (trimFilteredNext504 allow rows start) (packedReachablePair503 prev)
      (packedReachablePair503 (prev.append (filtered_paths_are_original_paths504 path))) := by
  induction path with
  | nil => exact .nil _
  | cons edge rest ih =>
    have extended := prev.append (.cons (every_filtered_edge_is_an_original_edge504 edge) (.nil _))
    exact .cons ((trim_filtered_next_exact504 allow (packedReachablePair503 prev)
      (packedReachablePair503 extended)).mpr edge) (ih extended)

private theorem every_trimmed_filtered_path_is_an_original_filtered_path504
    {allow : OriginProbeStep502 → Bool} {rows : List Equation} {start : Expr × Expr}
    {x y : PairedOriginNode503 rows start} (path : Path (trimFilteredNext504 allow rows start) x y) :
    Path (filteredPairedNext504 allow rows) x.val y.val := by
  induction path with
  | nil => exact .nil _
  | cons first _ rest => exact .cons ((trim_filtered_next_exact504 allow _ _).mp first) rest

def filteredPairedOriginSearch504 (allow : OriginProbeStep502 → Bool)
    (rows : List Equation) (start : Expr × Expr) : List (Expr × Expr) :=
  (reachable (trimFilteredNext504 allow rows start) (pairedOriginForest503 rows start).length
    (packedReachablePair503 (.nil start))).map Subtype.val

/-- The old finite expression forest is sufficient even when raw chases
cycle and the allowed action relation is a proper subset. -/
theorem finite_filtered_search_is_exact_for_identical_allowed_action_paths504
    (allow : OriginProbeStep502 → Bool) (rows : List Equation) (start finish : Expr × Expr) :
    finish ∈ filteredPairedOriginSearch504 allow rows start ↔
    ∃ path, OriginProbe502 [] start.1 path finish.1 ∧ OriginProbe502 rows start.2 path finish.2 ∧
      ∀ step ∈ path, allow step = true := by
  let vertices := (pairedOriginForest503 rows start).attach
  let initial : PairedOriginNode503 rows start := packedReachablePair503 (.nil start)
  have all (v : PairedOriginNode503 rows start) : v ∈ vertices := List.mem_attach _ _
  have enough : vertices.length ≤ (pairedOriginForest503 rows start).length := by simp [vertices]
  have exactSearch (v : PairedOriginNode503 rows start) :
      v ∈ reachable (trimFilteredNext504 allow rows start) (pairedOriginForest503 rows start).length initial ↔
      Path (trimFilteredNext504 allow rows start) initial v :=
    reachable_exact _ _ vertices all enough initial v
  constructor
  · intro there
    obtain ⟨node,found,rfl⟩ := List.mem_map.mp there
    exact filtered_origin_paths_recover_two_reads_and_every_filter_decision504
      (every_trimmed_filtered_path_is_an_original_filtered_path504 ((exactSearch node).mp found))
  · rintro ⟨path,source,actual,allowed⟩
    have raw := filtered_original_probes_make_one_shared_filtered_path504 source actual allowed
    have found := filtered_reaches_its_finite_product_graph504 allow (.nil start) raw
    exact List.mem_map.mpr ⟨_,(exactSearch _).mpr found,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
