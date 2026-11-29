import Yulang.GeneralDeclarativeI65I74G06NativeDeep499

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessModeCoverage357 (pattern_exact)
open RetainedFull445 (read_use_reconstructs_exact_placement445)

/-- The same original endpoints and the same ordered binding list are
reconstructed at every sufficient fuel, not some other semantic capture. -/
theorem exact_native_deep_read_has_sufficient_replay_fuel499
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    ∃ minimum, ∀ f : Nat, minimum ≤ f →
      ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩ := by
  refine DeepRead.rec
    (motive_1 := fun ctx p lo hi found _ =>
      ∃ minimum, ∀ f : Nat, minimum ≤ f → ∃ actual : DeepRead s capture ctx p lo hi found,
        replayG06Deep499 s capture f ctx p lo hi = some ⟨found,actual⟩)
    (motive_2 := fun ctx params ps lo hi found _ =>
      ∃ minimum, ∀ f : Nat, minimum ≤ f → ∃ actual : DeepArguments s capture ctx params ps lo hi found,
        replayG06DeepArgs499 s capture f ctx params ps lo hi = some ⟨found,actual⟩)
    (motive_3 := fun ctx param pat lo hi found _ =>
      ∃ minimum, ∀ f : Nat, minimum ≤ f → ∃ actual : DeepArgument s capture ctx param pat lo hi found,
        replayG06DeepArg499 s capture f ctx param pat lo hi = some ⟨found,actual⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro n l h ctx fact
    refine ⟨1,fun f positive => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have yes := (g06_native_value_has_exact_four_ordinary_atoms499 s _ _ _).mpr fact
      simp only [replayG06Deep499,dite_eq_left yes]
      exact ⟨_,rfl⟩
  · intro ctx ls hs found key ps params use fromUses mode child hyp
    obtain ⟨minimum,run⟩ := hyp
    refine ⟨minimum+1,fun f valid => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨actual,finished⟩ := run f (by omega)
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
    refine ⟨1,fun f positive => ?_⟩
    cases f with
    | zero => omega
    | succ f => exact ⟨.nil,rfl⟩
  · intro ctx param pat aa bb current params ps ls hs later a b hypL hypR
    obtain ⟨minL,runL⟩ := hypL
    obtain ⟨minR,runR⟩ := hypR
    refine ⟨max minL minR + 1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := runL f (by omega)
      obtain ⟨_,hr⟩ := runR f (by omega)
      simp only [replayG06DeepArgs499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat lo hi found next hyp
    obtain ⟨min,run⟩ := hyp
    refine ⟨min+1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := run f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat hi lo found next hyp
    obtain ⟨min,run⟩ := hyp
    refine ⟨min+1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,actual⟩ := run f (by omega)
      simp only [replayG06DeepArg499,actual,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro ctx pat left right a b first last hypL hypR
    obtain ⟨minL,runL⟩ := hypL
    obtain ⟨minR,runR⟩ := hypR
    refine ⟨max minL minR+1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨_,hl⟩ := runL f (by omega)
      obtain ⟨_,hr⟩ := runR f (by omega)
      simp only [replayG06DeepArg499,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover
    refine ⟨1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx lo hi read
    refine ⟨1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx hi lo read
    refine ⟨1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have good := (g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr read
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro n ctx a b first last
    refine ⟨1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have good := And.intro ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr first)
        ((g06_native_row_has_exact_four_ordinary_atoms499 ..).mpr last)
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩
  · intro pat ctx a b cover
    refine ⟨1,fun f enough => ?_⟩
    cases f with
    | zero => omega
    | succ f =>
      have good := (pattern_exact ..).mpr cover
      simp only [replayG06DeepArg499,dite_eq_left good]
      exact ⟨_,rfl⟩

theorem native_deep_read_is_exactly_finite_g06_fuel499
    (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (ctx : Bool) (pat : Pattern) (lo hi : Endpoint Nat) :
    (∃ f, checkG06Deep499 s capture f ctx pat lo hi = true) ↔
      ∃ found, Nonempty (DeepRead s capture ctx pat lo hi found) := by
  constructor
  · rintro ⟨_,h⟩
    exact checked_g06_native_deep_retains_exact_model_free_binding499 h
  · rintro ⟨_,⟨read⟩⟩
    obtain ⟨m,run⟩ := exact_native_deep_read_has_sufficient_replay_fuel499 read
    obtain ⟨_,atFuel⟩ := run m (Nat.le_refl _)
    exact ⟨m,by simp [checkG06Deep499,atFuel]⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
