import Yulang.GeneralDeclarativeI65I74NativeFuelExactReceipt506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open CommonRecursiveNominalIntervals (Endpoint)
open G06Scope498

def checkOriginalMixedNativeLeaves506 (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (bs : List Binding) : Bool :=
  bs.all fun b => checkLeafCapture505 s (c (nativeBindingName504 b)) b

theorem original_native_leaf_checks_iff_all_original_binding_sources506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (bs : List Binding) :
    checkOriginalMixedNativeLeaves506 s c bs = true ↔ ∀ b ∈ bs, Binding.Source s c b := by
  simp only [checkOriginalMixedNativeLeaves506,List.all_eq_true]
  constructor
  · intro h b seen
    exact (original_binding_depends_only_on_its_own_capture505 b
      (c:=c) (d:=fun _ => c (nativeBindingName504 b)) rfl).mpr
        ((checkLeafCapture505_exact s _ b).mp (h b seen))
  · intro h b seen
    exact (checkLeafCapture505_exact s _ b).mpr
      ((original_binding_depends_only_on_its_own_capture505 b
        (c:=c) (d:=fun _ => c (nativeBindingName504 b)) rfl).mp (h b seen))

theorem real_native_replay_bool_equals_the_leaf_check_at_its_actual_fuel506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (f : Nat) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    checkG06Deep499 s c f ctx p lo hi =
      match collectNativeObligations505 s f ctx p lo hi with
      | none => false
      | some r => checkOriginalMixedNativeLeaves506 s c r.leaves := by
  have h := congrArg Option.isSome (replay_native_fuel_has_same_exact_ordered_leaf_evaluation506
    s c f ctx p lo hi)
  rw [Option.isSome_map] at h
  change checkG06Deep499 s c f ctx p lo hi = _ at h
  cases res : collectNativeObligations505 s f ctx p lo hi with
  | none => simpa [evaluateNativeReceipt506,res] using h
  | some receipt =>
    simp only [evaluateNativeReceipt506,res,Option.bind_some] at h
    change checkG06Deep499 s c f ctx p lo hi =
      (if checkOriginalMixedNativeLeaves506 s c receipt.leaves = true
       then some receipt.leaves else none).isSome at h
    cases v : checkOriginalMixedNativeLeaves506 s c receipt.leaves <;> simpa [v] using h

/-- Extract only the actual authorized native bindings from one supplied fixed
wire: respect the original per-slot fuel and keep original argument/atom order. -/
def collectMixedExactFuelLeaves506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → Option (List Binding)
  | [],[],[] => some []
  | _::as,_::ps,.ordinary _::ws => collectMixedExactFuelLeaves506 s as ps ws
  | a::as,p::ps,.native i j f::ws => do
    let t ← nativeFixedTaskAtIndices505 s a p i j
    let r ← collectNativeObligations505 s f t.context t.written t.first t.last
    let rs ← collectMixedExactFuelLeaves506 s as ps ws
    pure (r.leaves ++ rs)
  | _,_,_ => none

/-- Pointwise equality of Boolean checkers, including short-fuel rejection,
malformed list alignment, and unauthorized source indices. -/
theorem old_mixed_bool_equals_ordinary_and_exact_fuel_native_leaves506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499) :
    checkG06MixedHeadList499 s c as ps ws =
      match collectMixedExactFuelLeaves506 s as ps ws with
      | none => false
      | some bs => checkOrdinaryPartOfMixed506 s c as ps ws &&
          checkOriginalMixedNativeLeaves506 s c bs := by
  induction as generalizing ps ws with
  | nil => cases ps <;> cases ws <;> rfl
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> rfl
    | cons p ps =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        cases w with
        | ordinary w =>
          simp only [checkG06MixedHeadList499,checkOrdinaryPartOfMixed506,collectMixedExactFuelLeaves506,
            ih ps ws]
          cases collectMixedExactFuelLeaves506 s as ps ws <;> simp [Bool.and_assoc]
        | native i j f =>
          simp only [checkG06MixedHeadList499,checkOrdinaryPartOfMixed506,collectMixedExactFuelLeaves506,
            ih ps ws,checkG06MixedHead499,checkG06NativeHead499]
          cases pair : readG06NativeSourcePair499 s a p i j with
          | none =>
            cases mode : checkG06ModeWindow499 s a p i j <;>
              simp [nativeFixedTaskAtIndices505,mode,pair,Bind.bind,Option.bind]
          | some pairData =>
            rcases pairData with ⟨l,h⟩
            cases mode : checkG06ModeWindow499 s a p i j
            · simp [nativeFixedTaskAtIndices505,mode,Bind.bind,Option.bind]
            · simp [nativeFixedTaskAtIndices505,mode,pair,Bind.bind,Option.bind]
              rw [real_native_replay_bool_equals_the_leaf_check_at_its_actual_fuel506]
              cases r : collectNativeObligations505 s f false (normalize p) l.endpoint h.endpoint <;>
                cases rest : collectMixedExactFuelLeaves506 s as ps ws <;>
                simp [checkOriginalMixedNativeLeaves506,List.all_append,
                  Bool.and_assoc,Bool.and_comm]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
