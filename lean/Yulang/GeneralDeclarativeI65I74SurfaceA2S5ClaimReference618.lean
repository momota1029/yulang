import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ClaimCache618

/-! Hoist work that depends on the actual call, not on a claimant's
destinations. Each claim still checks its own destinations for distinctness
and avoidance of every actual protected slot. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
open SurfaceA2Goal594 S1.File596 Packet609 Canonical610 Batch617

def valuesEncode (f : File) (ys : List WrittenOutput) : Bool :=
  ys.all fun y => (enumAtName f y.chosenValue).isSome

private theorem isSome_mapM_eq_all {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome = xs.all (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> cases t : xs.mapM f <;> simp [List.mapM_cons,h,t] at * <;> assumption

theorem literal_lookup_success_ignores_only_the_destinations
    (f : File) (rows : List (Nat × WrittenOutput)) :
    (rows.mapM (Legacy.literalBinding f)).isSome = valuesEncode f (rows.map Prod.snd) := by
  rw [isSome_mapM_eq_all]
  simp [valuesEncode,List.all_map,Legacy.literalBinding,Function.comp_def]

def claimSlotsPass (blocked : List Nat) (w : I116.FileWire) : Bool :=
  let zs := w.core.writePlaces.map Prod.fst
  decide zs.Nodup && zs.all (fun z => decide (z ∉ blocked))

def legacyAgainstReference (f : File) (q : Nat) (r' : Report) (w' : I116.FileWire)
    (r : Report) (w : I116.FileWire) : Bool :=
  decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
    claimSlotsPass (Legacy.originalBlockedSlots f q) w &&
    valuesEncode f (w'.core.writePlaces.map Prod.snd)

theorem legacy_can_reuse_original_values_but_not_claimed_slots
    (f : File) (q : Nat) (r' : Report) (w' : I116.FileWire) (r : Report) (w : I116.FileWire) :
    legacyAgainstReference f q r' w' r w =
      (decide (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w') &&
        Legacy.legacySideChecks f q w) := by
  by_cases eq : (r = r' ∧ Legacy.eraseDestinations w = Legacy.eraseDestinations w')
  · have outs : w.core.writePlaces.map Prod.snd = w'.core.writePlaces.map Prod.snd := by
      have h := congrArg (fun t : I116.FileWire => t.core.writePlaces.map Prod.snd) eq.2
      simpa only [Legacy.erasure_keeps_the_ordered_written_outputs] using h
    simp [legacyAgainstReference,eq,claimSlotsPass,Legacy.legacySideChecks,
      literal_lookup_success_ignores_only_the_destinations,outs,Bool.and_assoc]
  · simp [legacyAgainstReference,eq]

structure ClaimReference where
  report : Report
  physical : I116.FileWire
  erased : I116.FileWire
  blocked : List Nat
  originalValuesEncode : Bool

def makeClaimReference (q : Nat) (v : Result) : ClaimReference :=
  let (i,r,w) := v
  let f := i.entry.before.origins.file
  ⟨r,w,Legacy.eraseDestinations w,Legacy.originalBlockedSlots f q,
    valuesEncode f (w.core.writePlaces.map Prod.snd)⟩

def verdictAgainstReference (v : Option ClaimReference) (r : Report) (w : I116.FileWire) : Bool × Bool :=
  match v with
  | none => (false,false)
  | some c =>
    (decide (r = c.report ∧ w = c.physical),
      decide (r = c.report ∧ Legacy.eraseDestinations w = c.erased) &&
        claimSlotsPass c.blocked w && c.originalValuesEncode)

theorem exact_reference_accepts_each_claim_on_its_own_written_destinations
    (c : Option Result) (q : Nat) (r : Report) (w : I116.FileWire) :
    verdictAgainstReference (c.map (makeClaimReference q)) r w =
      (decide (c.map Prod.snd = some (r,w)),legacyFromRoute c q r w) := by
  cases c with
  | none => simp [verdictAgainstReference,legacyFromRoute]
  | some v =>
    obtain ⟨i,r',w'⟩ := v
    apply Prod.ext
    · simp only [Option.map_some,verdictAgainstReference,makeClaimReference,
        Option.some.injEq,Prod.mk.injEq,eq_comm]
    · exact legacy_can_reuse_original_values_but_not_claimed_slots
        i.entry.before.origins.file q r' w' r w

def checkClaimReferences618 (b : ByteArray) (claims : List Proposed) : List (Bool × Bool) :=
  match buildSharedInput b with
  | none => claims.map fun _ => (false,false)
  | some x =>
    let refs := (claims.map Prod.fst).eraseDups.map fun q => (q,(routeAt x q).map (makeClaimReference q))
    claims.map fun (q,r,w) => verdictAgainstReference ((readMemoIndex refs q).getD none) r w

theorem using_one_reference_per_call_preserves_every_ordered_verdict
    (b : ByteArray) (claims : List Proposed) :
    checkClaimReferences618 b claims = combinedClaimCache b claims := by
  cases s : buildSharedInput b with
  | none => simp [s,checkClaimReferences618,combinedClaimCache]
  | some x =>
    simp only [s,checkClaimReferences618,combinedClaimCache]
    apply List.map_congr_left
    intro cl hc
    rcases cl with ⟨q,r,w⟩
    have hq : q ∈ (claims.map Prod.fst).eraseDups := List.mem_eraseDups.mpr
      (List.mem_map.mpr ⟨(q,r,w),hc,rfl⟩)
    simp only [memoized_source_index_keeps_its_exact_value _ _ q hq,Option.getD_some]
    exact exact_reference_accepts_each_claim_on_its_own_written_destinations (routeAt x q) q r w

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Batch617.ClaimCache618
