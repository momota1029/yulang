import Yulang.GeneralDeclarativeI65I74OriginalStructuralCatalogueExact506
import Yulang.GeneralDeclarativeI65I74OriginalIndexedPathTable506
import Yulang.GeneralDeclarativeI65I74G06RecursiveWhere499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Read)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeWitnessBound349 (Range)
open GeneralDeclarativeBounds319 (Tracks)
open GeneralNominalExpressionIntervals237 (reads)

/-- A finite baseline for discovering positive structural evidence with the
original capture held fixed, using only indexed physical rows. -/
def findFixedOriginalRead507 (s : GeneralDeclarativeHead320.State) (c : Nat → Capture)
    (m : Mode) (n : Nat) (e : Expr) : Option G06ReadWire499 :=
  (originalStructuralWireCatalogue506 s n e).find? (checkG06Read499 s c m n e)

theorem fixed_original_read_returns_a_checked_wire507
    {s : GeneralDeclarativeHead320.State} {c : Nat → Capture} {m : Mode} {n : Nat}
    {e : Expr} {w : G06ReadWire499} (h : findFixedOriginalRead507 s c m n e = some w) :
    checkG06Read499 s c m n e w = true := List.find?_some h

theorem fixed_original_read_exists_exactly_for_old_read507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (n : Nat) (e : Expr) :
    (findFixedOriginalRead507 s c m n e).isSome = true ↔ Read s c m n e := by
  constructor
  · intro h
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp h
    exact checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _
      w (fixed_original_read_returns_a_checked_wire507 found)
  · intro h
    obtain ⟨w,hw⟩ := existing_read_has_finite_g06_wire499 h
    unfold findFixedOriginalRead507
    exact List.find?_isSome.mpr (original_structural_wire_catalogue_covers_each_accepted_read506 s c m n e w hw)

/-- Both directed paths are obtained with their real old row labels. The
lower-to-center and center-to-upper paths are not interchangeable. -/
def findFixedOriginalRange507 (s : GeneralDeclarativeHead320.State) (c : Capture) : Option Range := do
  let lo ← readOriginalIndexedBoundPath506 s c.lower c.center
  let hi ← readOriginalIndexedBoundPath506 s c.center c.upper
  pure ⟨lo,hi⟩

theorem fixed_original_range_returns_a_checked_track507
    {s : GeneralDeclarativeHead320.State} {c : Capture} {r : Range}
    (h : findFixedOriginalRange507 s c = some r) :
    GeneralDeclarativeWitnessBound349.fits s c r = true := by
  unfold findFixedOriginalRange507 at h
  change (Option.bind _ (fun lo => Option.bind _ (fun hi => some (⟨lo,hi⟩ : Range)))) = _ at h
  obtain ⟨lo,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi,hu,hr⟩ := Option.bind_eq_some_iff.mp h
  cases hr
  exact Bool.and_eq_true_iff.mpr ⟨returned_original_indexed_bound_is_an_actual_old_wire_path506 _ _ _ hl,
    returned_original_indexed_bound_is_an_actual_old_wire_path506 _ _ _ hu⟩

theorem fixed_original_range_exists_exactly_for_old_bounds507
    (s : GeneralDeclarativeHead320.State) (c : Capture) :
    (findFixedOriginalRange507 s c).isSome = true ↔ GeneralDeclarativeDemand320.Bounds s c := by
  constructor
  · rintro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    exact GeneralDeclarativeWitnessBound349.bounds_sound (fixed_original_range_returns_a_checked_track507 hr)
  · rintro ⟨lo,hi⟩
    have l : (readOriginalIndexedBoundPath506 s c.lower c.center).isSome = true := by
      rw [read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506]
      simpa [OpenTail414.checkDirectBound496] using (OpenTail414.check_directed_bound_exact496 _ _ _).mpr lo
    have u : (readOriginalIndexedBoundPath506 s c.center c.upper).isSome = true := by
      rw [read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506]
      simpa [OpenTail414.checkDirectBound496] using (OpenTail414.check_directed_bound_exact496 _ _ _).mpr hi
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp l
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp u
    simp [findFixedOriginalRange507,hx,hy]

def findFixedOriginalTracks507 (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) :
    List Nat → Option (List Range)
  | [] => some []
  | n::ns => do
    let w ← findFixedOriginalRange507 s (c n)
    let ws ← findFixedOriginalTracks507 s c ns
    pure (w::ws)

theorem fixed_original_tracks_return_ordered_checked_paths507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (ns : List Nat) {ws : List Range}
    (h : findFixedOriginalTracks507 s c ns = some ws) :
    GeneralDeclarativeWitnessReceipt349.checks (fun n => GeneralDeclarativeWitnessBound349.fits s (c n)) ns ws = true := by
  induction ns generalizing ws with
  | nil => cases h; rfl
  | cons n ns ih =>
    change (Option.bind _ (fun a => Option.bind _ (fun b => some (a::b)))) = _ at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,hw⟩ := Option.bind_eq_some_iff.mp h
    cases hw
    exact Bool.and_eq_true_iff.mpr ⟨fixed_original_range_returns_a_checked_track507 ha,ih hb⟩

theorem fixed_original_tracks_complete_for_each_original_binder507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (ns : List Nat)
    (h : ∀ n ∈ ns, GeneralDeclarativeDemand320.Bounds s (c n)) :
    (findFixedOriginalTracks507 s c ns).isSome = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp
      ((fixed_original_range_exists_exactly_for_old_bounds507 s (c n)).mpr (h n List.mem_cons_self))
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))
    simp [findFixedOriginalTracks507,ha,hb]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
