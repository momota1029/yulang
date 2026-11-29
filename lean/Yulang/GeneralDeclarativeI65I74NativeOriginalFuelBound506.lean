import Yulang.GeneralDeclarativeI65I74NativeDeepShape504

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open SourceSupport502 (nativePatternMass504 nativePatternListMass504)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessModeCoverage357 (pattern_exact)
open RetainedFull445 (read_use_reconstructs_exact_placement445)

/-- The same original endpoints and the same ordered binding list are
reconstructed at every sufficient fuel, not some other semantic capture. -/
theorem bounded_original_native_replay_keeps_every_ordered_leaf506
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    ∀ f : Nat, 2*nativePatternMass504 p+2 ≤ f →
      ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩ := by
  refine DeepRead.rec
    (motive_1 := fun ctx p lo hi found _ =>
      ∀ f : Nat, 2*nativePatternMass504 p+2 ≤ f →
      ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩)
    (motive_2 := fun ctx params ps lo hi found _ =>
      ∀ f : Nat, 2*nativePatternListMass504 ps+2 ≤ f →
      ∃ actual : DeepArguments s capture ctx params ps lo hi found,
        replayG06DeepArgs499 s capture f ctx params ps lo hi = some ⟨found,actual⟩)
    (motive_3 := fun ctx param pat lo hi found _ =>
      ∀ f : Nat, 2*nativePatternMass504 pat+3 ≤ f →
      ∃ actual : DeepArgument s capture ctx param pat lo hi found,
        replayG06DeepArg499 s capture f ctx param pat lo hi = some ⟨found,actual⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro n l h ctx fact
    intro f positive
    cases f with
    | zero => omega
    | succ f =>
      have yes := (g06_native_value_has_exact_four_ordinary_atoms499 s _ _ _).mpr fact
      simp only [replayG06Deep499,dite_eq_left yes]
      exact ⟨_,rfl⟩
  · intro ctx ls hs found key ps params use fromUses mode child hyp
    intro f valid
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨actual,finished⟩ := hyp f (by simp [nativePatternMass504] at valid; omega)
      simp only [replayG06Deep499, read_use_reconstructs_exact_placement445 use,Bind.bind,Option.bind]
      split
      · split
        · rename_i impossible
          rw [fromUses] at impossible
          cases impossible
        · rename_i seen exactUse
          have same := Option.some.inj (exactUse.symm.trans fromUses)
          subst seen
          simp only [dite_eq_left mode,finished]
          exact ⟨_,rfl⟩
      · rename_i impossible
        simp at impossible
  · intro ctx
    intro f positive
    cases f with
    | zero => omega
    | succ f => exact ⟨.nil,rfl⟩
  · intro ctx param pat aa bb current params ps ls hs later a b hypL hypR
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := hypL f (by simp [nativePatternListMass504] at enough; omega)
      obtain ⟨_,hr⟩ := hypR f (by simp [nativePatternListMass504] at enough; omega)
      simp only [replayG06DeepArgs499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat lo hi found next hyp
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := hyp f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat hi lo found next hyp
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := hyp f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat left right a b first last hypL hypR
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := hypL f (by omega)
      obtain ⟨_,hr⟩ := hypR f (by omega)
      simp only [replayG06DeepArg499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx lo hi read
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx hi lo read
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx a b first last
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := And.intro ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr first)
        ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr last)
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover
    intro f enough
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩

theorem original_native_bool_accepts_at_pattern_bound506
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) (f : Nat)
    (enough : 2*nativePatternMass504 p+2 ≤ f) :
    checkG06Deep499 s capture f ctx p lo hi = true := by
  obtain ⟨_,h⟩ := bounded_original_native_replay_keeps_every_ordered_leaf506 d f enough
  simp [checkG06Deep499,h]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
