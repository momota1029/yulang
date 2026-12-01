import Yulang.GeneralDeclarativeI65I74G06ModeWindow499

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Origin ModeWindow)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

def anyAuthorisedNativeWindow504 (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) : Bool :=
  let slots := List.range s.origins.length
  slots.any fun lo => slots.any fun hi => checkG06ModeWindow499 s a p lo hi

private theorem pair_read_uses_actual_indices504 {s : GeneralDeclarativeI65.State}
    {a : Capture} {p : Pattern} {i j : Nat} {l h : Origin}
    (read : readG06NativeSourcePair499 s a p i j = some (l,h)) :
    i < s.origins.length ∧ j < s.origins.length := by
  unfold readG06NativeSourcePair499 at read
  change (s.origins[i]?.bind fun l => s.origins[j]?.bind fun h =>
    if checkG06NativeEndpoints499 a s p l h then some (l,h) else none) = some (l,h) at read
  obtain ⟨x,first,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨y,last,_⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨List.getElem?_eq_some_iff.mp first |>.1,List.getElem?_eq_some_iff.mp last |>.1⟩

/-- Exact relative to the original ModeWindow. A closed gate merely
withholds this repair route; it is not a program diagnostic. -/
theorem native_window_search_is_exact504 (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) :
    anyAuthorisedNativeWindow504 s a p = true ↔ Nonempty (ModeWindow s a p) := by
  simp only [anyAuthorisedNativeWindow504,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,_,j,_,verified⟩
    obtain ⟨window,_⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 s a p i j verified
    exact ⟨window⟩
  · rintro ⟨window⟩
    obtain ⟨i,j,read,verified⟩ := every_original_g06_mode_window_has_exact_indexed_replay499 window
    have inBounds := pair_read_uses_actual_indices504 read
    exact ⟨i,inBounds.1,j,inBounds.2,verified⟩

theorem false_native_window_search_excludes_exactly_the_original_window504
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) :
    anyAuthorisedNativeWindow504 s a p = false ↔ ¬ Nonempty (ModeWindow s a p) := by
  rw [← native_window_search_is_exact504]
  cases anyAuthorisedNativeWindow504 s a p <;> simp

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
