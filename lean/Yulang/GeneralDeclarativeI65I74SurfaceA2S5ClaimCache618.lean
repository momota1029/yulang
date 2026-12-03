import Yulang.GeneralDeclarativeI65I74SurfaceA2S5BatchMemo617

/-! Share both file preparation and the
route result for each distinct requested claim index without changing
the independently interpreted physical and legacy verdicts. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
open SurfaceA2Goal594 Packet609 Canonical610 RoleScan613 RootReuse614 Batch617

abbrev Result := IndexedEntry × (Report × I116.FileWire)

def routeAt (x : SharedInput) (q : Nat) : Option Result := do
  let (i,entries) ← indexedAt x q
  let rw ← pairWithCachedRootScan q i entries
  return (i,rw)

theorem route_cache_projects_to_the_existing_one_call_evaluation
    (x : SharedInput) (q : Nat) :
    (routeAt x q).map Prod.snd = evalAt x q := by
  cases h : indexedAt x q with
  | none => simp [routeAt,evalAt,h]
  | some a =>
    rcases a with ⟨i,entries⟩
    cases hp : pairWithCachedRootScan q i entries <;> simp [routeAt,evalAt,h,hp]

def legacyFromRoute (route : Option Result) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match route with
  | none => false
  | some (i,r',w') => decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
    Legacy.legacySideChecks i.entry.before.origins.file q w

theorem route_cache_legacy_uses_the_same_original_file_and_claim
    (x : SharedInput) (q : Nat) (r : Report) (w : I116.FileWire) :
    legacyFromRoute (routeAt x q) q r w = legacyAt x q r w := by
  cases h : indexedAt x q with
  | none => simp [routeAt,legacyFromRoute,legacyAt,h]
  | some a =>
    rcases a with ⟨i,entries⟩
    cases hp : pairWithCachedRootScan q i entries with
    | none => simp [routeAt,legacyFromRoute,legacyAt,h,hp]
    | some rw =>
      rcases rw with ⟨rr,ww⟩
      simp [routeAt,legacyFromRoute,legacyAt,h,hp]

def combinedClaimCache (b : ByteArray) (claims : List Proposed) : List (Bool × Bool) :=
  match buildSharedInput b with
  | none => claims.map fun _ => (false,false)
  | some x =>
    let byCall := (claims.map Prod.fst).eraseDups.map fun q => (q,routeAt x q)
    claims.map fun (q,r,w) =>
      let cache := (readMemoIndex byCall q).getD none
      (decide (cache.map Prod.snd = some (r,w)),legacyFromRoute cache q r w)

theorem combined_claim_cache_preserves_each_own_physical_and_legacy_verdict
    (b : ByteArray) (claims : List Proposed) :
    (combinedClaimCache b claims).map Prod.fst = checkBatchPhysical617 b claims ∧
      (combinedClaimCache b claims).map Prod.snd = checkBatchLegacy617 b claims := by
  cases h : buildSharedInput b with
  | none =>
    simp [combinedClaimCache,checkBatchPhysical617,checkBatchLegacy617,h,Function.comp_def]
  | some x =>
    simp only [combinedClaimCache,checkBatchPhysical617,checkBatchLegacy617,h,List.map_map]
    constructor <;> apply List.map_congr_left <;> intro cl hc <;> rcases cl with ⟨q,r,w⟩ <;>
      have hq : q ∈ (claims.map Prod.fst).eraseDups := List.mem_eraseDups.mpr
        (List.mem_map.mpr ⟨(q,r,w),hc,rfl⟩)
    · simp only [Function.comp_def,memoized_source_index_keeps_its_exact_value (routeAt x) _ q hq,
        Option.getD_some,route_cache_projects_to_the_existing_one_call_evaluation]
    · simp only [Function.comp_def,memoized_source_index_keeps_its_exact_value (routeAt x) _ q hq,
        Option.getD_some,route_cache_legacy_uses_the_same_original_file_and_claim]


theorem combined_claim_cache_is_exactly_the_ordered_pair_of_old_maps
    (b : ByteArray) (claims : List Proposed) :
    combinedClaimCache b claims =
      (checkBatchPhysical617 b claims).zip (checkBatchLegacy617 b claims) := by
  have h (xs : List (Bool × Bool)) : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a,b⟩
      simp [ih]
  have equal := combined_claim_cache_preserves_each_own_physical_and_legacy_verdict b claims
  calc
    _ = ((combinedClaimCache b claims).map Prod.fst).zip
          ((combinedClaimCache b claims).map Prod.snd) := (h _).symm
    _ = _ := by rw [equal.1,equal.2]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
