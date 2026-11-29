import Yulang.GeneralDeclarativeI65I74G06ModeWindow499
import Yulang.GeneralDeclarativeI65I74G06NativeDeepExact499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

inductive G06HeadWire499 where
  | ordinary (center : G06CenterWire499)
  | native (lower upper fuel : Nat)

def checkG06NativeHead499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (a : Capture) (p : Pattern) (i j f : Nat) : Bool :=
  match readG06NativeSourcePair499 s a p i j with
  | none => false
  | some (l,h) =>
    checkG06ModeWindow499 s a p i j &&
      checkG06Deep499 s capture f false (normalize p) l.endpoint h.endpoint

def checkG06MixedHead499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (a : Capture) (p : Pattern) : G06HeadWire499 → Bool
  | .ordinary center =>
    checkG06OrdinaryHead499 s.current.ordinary (authoredRegistry s.current).constructors
      (interpretation s.current.environment.source.snapshot) capture a p center
  | .native i j f => checkG06NativeHead499 s capture a p i j f

theorem checked_g06_mixed_head_is_original_deep_head499
    (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) (a : Capture) (p : Pattern)
    (w : G06HeadWire499) (yes : checkG06MixedHead499 s capture a p w = true) :
    DeepHead s capture a p := by
  cases w with
  | ordinary center =>
    exact .ordinary ((g06_arbitrary_ordinary_head_iff_finite_center_wire499 _ _ _ _ _ _).mp ⟨center,yes⟩)
  | native i j f =>
    cases read : readG06NativeSourcePair499 s a p i j with
    | none => simp [checkG06MixedHead499,checkG06NativeHead499,read] at yes
    | some data =>
      obtain ⟨l,h⟩ := data
      simp only [checkG06MixedHead499,checkG06NativeHead499,read,Bool.and_eq_true] at yes
      obtain ⟨mode,same⟩ := checked_g06_declared_window_stays_at_the_two_indexed_origins499 s a p i j yes.1
      have ends := Option.some.inj (read.symm.trans same)
      rcases Prod.mk.inj ends with ⟨L,H⟩
      obtain ⟨found,⟨deep⟩⟩ := checked_g06_native_deep_retains_exact_model_free_binding499 yes.2
      rw [L,H] at deep
      exact .declared mode deep

theorem every_original_deep_head_has_an_exact_finite_mixed_wire499
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture} {a : Capture} {p : Pattern}
    (given : DeepHead s capture a p) :
    ∃ w, checkG06MixedHead499 s capture a p w = true := by
  cases given with
  | ordinary proof =>
    obtain ⟨w,accepted⟩ := (g06_arbitrary_ordinary_head_iff_finite_center_wire499 _ _ _ _ _ _).mpr proof
    exact ⟨.ordinary w,accepted⟩
  | declared mode deep =>
    obtain ⟨i,j,pair,accepted⟩ := every_original_g06_mode_window_has_exact_indexed_replay499 mode
    obtain ⟨f,matched⟩ := (native_deep_read_is_exactly_finite_g06_fuel499 _ _ _ _ _ _).mpr
      ⟨_,⟨deep⟩⟩
    exact ⟨.native i j f,by simp [checkG06MixedHead499,checkG06NativeHead499,pair,accepted,matched]⟩

def checkG06MixedHeadList499 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) :
    List Capture → List Pattern → List G06HeadWire499 → Bool
  | [],[],[] => true
  | a::as,p::ps,w::ws => checkG06MixedHead499 s capture a p w &&
      checkG06MixedHeadList499 s capture as ps ws
  | _,_,_ => false

theorem exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499
    (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (as : List Capture) (ps : List Pattern) :
    (∃ ws, checkG06MixedHeadList499 s capture as ps ws = true) ↔
      All₂ (DeepHead s capture) as ps := by
  constructor
  · induction as generalizing ps with
    | nil =>
      cases ps with
      | nil => exact fun _ => .nil
      | cons _ _ => rintro ⟨w,yes⟩; cases w <;> contradiction
    | cons a as ih =>
      cases ps with
      | nil => rintro ⟨w,yes⟩; cases w <;> contradiction
      | cons p ps =>
        rintro ⟨w,yes⟩
        cases w with
        | nil => contradiction
        | cons w ws =>
          obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp yes
          exact .cons (checked_g06_mixed_head_is_original_deep_head499 _ _ _ _ _ first)
            (ih ps ⟨ws,rest⟩)
  · intro given
    induction given with
    | nil => exact ⟨[],rfl⟩
    | cons first _ ih =>
      obtain ⟨w,h⟩ := every_original_deep_head_has_an_exact_finite_mixed_wire499 first
      obtain ⟨ws,rest⟩ := ih
      exact ⟨w::ws,Bool.and_eq_true_iff.mpr ⟨h,rest⟩⟩

def checkG06OriginalMixedHeadList499 {p : FullProblem} (a : G06OriginalSite498 p) :
    List G06HeadWire499 → Bool :=
  checkG06MixedHeadList499 p.old.state.core a.frame.input p.old.root.demand.arguments a.frame.decl.head

theorem g06_original_mixed_head_receipts_are_exact499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ ws, checkG06OriginalMixedHeadList499 a ws = true) ↔ G06OriginalHeadSpan499 a :=
  exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
