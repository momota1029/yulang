import Yulang.GeneralDeclarativeI65I74FixedWhereSharedTable507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralNominalExpressionIntervals237 (reads)
open GeneralDeclarativeDemand320 (WhereArg)

def findLocalWhereArgOnTable507 (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506) (cat : Constructors)
    (interp : Interpretation) (c : Nat → Capture) (arg : Capture) (pat : Pattern) : Option G06WhereWire499 := do
  let e ← translate cat interp pat
  let ts ← findFixedTracksOnTable507 tab c (reads e)
  let lo ← localStructuralWire507 s tab c .lower arg.lower e
  let ce ← localStructuralWire507 s tab c .actual arg.center e
  let hi ← localStructuralWire507 s tab c .upper arg.upper e
  pure ⟨ts,lo,ce,hi⟩

theorem returned_local_where_arg_passes_the_old_checker507
    {s : GeneralDeclarativeHead320.State} {cat : Constructors} {interp : Interpretation}
    {c : Nat → Capture} {arg : Capture} {pat : Pattern} {w : G06WhereWire499}
    (found : findLocalWhereArgOnTable507 s (originalIndexedBoundTable506 s) cat interp c arg pat = some w) :
    checkG06RecursiveWhereArg499 s cat interp c arg pat w = true := by
  unfold findLocalWhereArgOnTable507 at found
  change (Option.bind _ (fun e => Option.bind _ (fun ts =>
    Option.bind _ (fun lo => Option.bind _ (fun ce => Option.bind _ (fun hi => some (⟨ts,lo,ce,hi⟩ : G06WhereWire499))))))) = _ at found
  obtain ⟨e,he,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ts,ht,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨lo,hl,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ce,hc,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨hi,hh,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  rw [shared_table_finds_identical_ordered_tracks507] at ht
  have tracked : checkG06Tracks499 s c e ts = true := fixed_original_tracks_return_ordered_checked_paths507 _ _ _ ht
  simp [checkG06RecursiveWhereArg499,he,tracked,
    local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hl,
    local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hc,
    local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hh]

/-- Old source truth for this exact input and the fixed capture; absence of a
wire is not a policy verdict or semantic impossibility in models. -/
theorem local_where_arg_search_exactly_the_old_judgment507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (c : Nat → Capture) (arg : Capture) (pat : Pattern) :
    (findLocalWhereArgOnTable507 s (originalIndexedBoundTable506 s) cat interp c arg pat).isSome = true ↔ WhereArg s cat interp c arg pat := by
  constructor
  · intro h
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp h
    exact checked_g06_recursive_where_arg_is_ordinary499
      (returned_local_where_arg_passes_the_old_checker507 found)
  · rintro ⟨e,he,ts,lo,ce,hi⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp
      (fixed_original_tracks_complete_for_each_original_binder507 s c (reads e) ts)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ((local_structural_producer_is_exact_for_the_old_read507 ..).mpr lo)
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp ((local_structural_producer_is_exact_for_the_old_read507 ..).mpr ce)
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp ((local_structural_producer_is_exact_for_the_old_read507 ..).mpr hi)
    simp [findLocalWhereArgOnTable507,he,shared_table_finds_identical_ordered_tracks507,ha,hb,hd,hf]

/-- Convenience entry for one request. Whole clauses instead reuse one table. -/
def findOriginalWhereArg507 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (c : Nat → Capture) (arg : Capture) (pat : Pattern) : Option G06WhereWire499 :=
  findLocalWhereArgOnTable507 s (originalIndexedBoundTable506 s) cat interp c arg pat

theorem returned_original_where_arg_passes_the_old_checker507
    {s : GeneralDeclarativeHead320.State} {cat : Constructors} {interp : Interpretation}
    {c : Nat → Capture} {arg : Capture} {pat : Pattern} {w : G06WhereWire499}
    (yes : findOriginalWhereArg507 s cat interp c arg pat = some w) :
    checkG06RecursiveWhereArg499 s cat interp c arg pat w = true :=
  returned_local_where_arg_passes_the_old_checker507 yes

theorem original_where_arg_search_exactly_the_old_judgment507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (c : Nat → Capture) (arg : Capture) (pat : Pattern) :
    (findOriginalWhereArg507 s cat interp c arg pat).isSome = true ↔ WhereArg s cat interp c arg pat :=
  local_where_arg_search_exactly_the_old_judgment507 _ _ _ _ _ _

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
