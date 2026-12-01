import Yulang.GeneralDeclarativeI65I74CompleteOriginalHeadAlternatives506

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarationPatterns (Pattern)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- At a fixed capture there is no cross-position search: find a wire for
each original position separately and keep it in order. -/
def findHeadWireAtFixedCapture507 (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (a : Capture) (p : Pattern) : Option G06HeadWire499 :=
  (originalMixedHeadAlternatives506 s a p).find? (checkG06MixedHead499 s c a p)

theorem fixed_capture_head_can_find_every_actual_deep_head507
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (a : Capture) (p : Pattern)
    (h : DeepHead s c a p) : (findHeadWireAtFixedCapture507 s c a p).isSome = true := by
  obtain ⟨w,yes⟩ := every_original_deep_head_has_an_exact_finite_mixed_wire499 h
  exact List.find?_isSome.mpr (original_mixed_alternatives_cover_every_successful_old_head_wire506 s c a p w yes)

def findHeadsAtFixedCapture507 (s : GeneralDeclarativeI65.State) (c : Nat → Capture) :
    List Capture → List Pattern → Option (List G06HeadWire499)
  | [],[] => some []
  | a::as,p::ps => do
    let h ← findHeadWireAtFixedCapture507 s c a p
    let hs ← findHeadsAtFixedCapture507 s c as ps
    pure (h::hs)
  | _,_ => none

theorem fixed_capture_head_list_replays_in_original_order507
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (as : List Capture) (ps : List Pattern)
    {ws : List G06HeadWire499} (found : findHeadsAtFixedCapture507 s c as ps = some ws) :
    checkG06MixedHeadList499 s c as ps ws = true := by
  induction as generalizing ps ws with
  | nil => cases ps with
    | nil => cases found; rfl
    | cons _ _ => contradiction
  | cons a as ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      change (Option.bind _ (fun x => Option.bind _ (fun y => some (x::y)))) = _ at found
      obtain ⟨a',ha',found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨b,hb,found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      exact Bool.and_eq_true_iff.mpr ⟨List.find?_some ha',ih _ hb⟩

theorem fixed_capture_heads_exactly_original_deep_heads507
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (as : List Capture) (ps : List Pattern) :
    (findHeadsAtFixedCapture507 s c as ps).isSome = true ↔ All₂ (DeepHead s c) as ps := by
  constructor
  · intro h
    obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp h
    exact (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mp
      ⟨ws,fixed_capture_head_list_replays_in_original_order507 _ _ _ _ hw⟩
  · intro h
    induction h with
    | nil => rfl
    | @cons a p as ps hd tl ih =>
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (fixed_capture_head_can_find_every_actual_deep_head507 _ _ _ _ hd)
      obtain ⟨vs,hv⟩ := Option.isSome_iff_exists.mp ih
      simp [findHeadsAtFixedCapture507,hw,hv]

def findHeadAtOriginalFrame507 {p : FullProblem} (a : G06OriginalSite498 p) :
    Option (List G06HeadWire499) :=
  findHeadsAtFixedCapture507 p.old.state.core a.frame.input p.old.root.demand.arguments a.frame.decl.head

theorem fixed_frame_head_list_search_has_exact_original_meaning507
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (findHeadAtOriginalFrame507 a).isSome = true ↔ G06OriginalHeadSpan499 a :=
  fixed_capture_heads_exactly_original_deep_heads507 _ _ _ _

theorem returned_fixed_frame_head_list_passes_original_verifier507
    {p : FullProblem} {a : G06OriginalSite498 p} {ws : List G06HeadWire499}
    (h : findHeadAtOriginalFrame507 a = some ws) : checkG06OriginalMixedHeadList499 a ws = true :=
  fixed_capture_head_list_replays_in_original_order507 _ _ _ _ h

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
