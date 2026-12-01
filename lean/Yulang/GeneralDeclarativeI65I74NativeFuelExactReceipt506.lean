import Yulang.GeneralDeclarativeI65I74ProjectionPinnedMixed506

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarativeWitnessSparseIntervals357 (names)
open GeneralDeclarativeWitnessModeCoverage357 (pattern)
open G06Scope498

/-- Receipt evaluation restores precisely the original atom tests in order. -/
def evaluateNativeReceipt506 (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    {F : (Nat → Capture) → List Binding → Type}
    (r : Option (NativeBindingObligations505 s F)) : Option (List Binding) :=
  r.bind fun ob =>
    if ob.leaves.all (fun b => checkLeafCapture505 s (c (nativeBindingName504 b)) b)
    then some ob.leaves else none

private theorem replay_transform_projection506 {F G : List Binding → Type}
    (r : Option (Σ bs,F bs)) (mapRead : ∀ xs, F xs → G xs) :
    (r.bind fun x => some (⟨x.1,mapRead x.1 x.2⟩ : Σ bs,G bs)).map Sigma.fst =
      r.map Sigma.fst := by
  cases r <;> rfl

private theorem receipt_transform_evaluation506 {s : GeneralDeclarativeI65.State} {c : Nat → Capture}
    {F G : (Nat → Capture) → List Binding → Type}
    (r : Option (NativeBindingObligations505 s F))
    (mapRead : ∀ d xs, F d xs → G d xs) :
    evaluateNativeReceipt506 s c (r.bind fun x => some (x.transform mapRead)) =
      evaluateNativeReceipt506 s c r := by
  cases r <;> rfl

private theorem replay_concat_projection506 {F G H : List Binding → Type}
    (l : Option (Σ bs,F bs)) (r : Option (Σ bs,G bs))
    (joinRead : ∀ xs ys, F xs → G ys → H (xs++ys)) :
    (l.bind fun x => r.bind fun y =>
      some (⟨x.1++y.1,joinRead x.1 y.1 x.2 y.2⟩ : Σ bs,H bs)).map Sigma.fst =
      (l.map Sigma.fst).bind fun xs => (r.map Sigma.fst).bind fun ys => some (xs++ys) := by
  cases l <;> cases r <;> rfl

private theorem receipt_concat_evaluation506 {s : GeneralDeclarativeI65.State} {c : Nat → Capture}
    {F G H : (Nat → Capture) → List Binding → Type}
    (l : Option (NativeBindingObligations505 s F)) (r : Option (NativeBindingObligations505 s G))
    (joinRead : ∀ d xs ys, F d xs → G d ys → H d (xs++ys)) :
    evaluateNativeReceipt506 s c (l.bind fun x => r.bind fun y => some (x.concat y joinRead)) =
      (evaluateNativeReceipt506 s c l).bind fun xs =>
        (evaluateNativeReceipt506 s c r).bind fun ys => some (xs++ys) := by
  cases l with
  | none => rfl
  | some x =>
    cases r with
    | none =>
      unfold evaluateNativeReceipt506
      simp only [Option.bind_some,Option.bind_none]
      split <;> rfl
    | some y =>
      simp only [evaluateNativeReceipt506,Option.bind_some,NativeBindingObligations505.concat,List.all_append]
      cases x.leaves.all (fun b => checkLeafCapture505 s (c (nativeBindingName504 b)) b) <;>
        cases y.leaves.all (fun b => checkLeafCapture505 s (c (nativeBindingName504 b)) b) <;> rfl

mutual
theorem replay_native_fuel_has_same_exact_ordered_leaf_evaluation506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (f : Nat) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    (replayG06Deep499 s c f ctx p lo hi).map Sigma.fst =
      evaluateNativeReceipt506 s c (collectNativeObligations505 s f ctx p lo hi) := by
  cases f with
  | zero => rfl
  | succ f =>
    cases p <;> cases lo <;> cases hi <;> try rfl
    · rename_i n a b
      by_cases yes : g06ValueBinding499 s (c n) a b = true <;>
        simp [replayG06Deep499,collectNativeObligations505,evaluateNativeReceipt506,
          NativeBindingObligations505.single,nativeBindingName504,checkLeafCapture505,yes]
    · rename_i key ps low ls high hs
      by_cases equal : low=key ∧ high=key
      · have eqL := equal.1
        have eqH := equal.2
        subst low
        subst high
        simp only [replayG06Deep499,collectNativeObligations505,eq_self,and_self,dite_true,Bind.bind]
        cases readUse s.current.environment key ps.length with
        | none => rfl
        | some u =>
          simp only [Option.bind_some]
          split
          · rename_i empty₁
            split
            · rfl
            · rename_i params nonempty
              rw [empty₁] at nonempty
              contradiction
          · rename_i params known
            by_cases place : s.modes[key]? = some params
            · simp only [dite_eq_left place,Option.pure_def]
              split
              · rename_i empty₂
                rw [empty₂] at known
                contradiction
              · rename_i other seen
                have eq := Option.some.inj (known.symm.trans seen)
                subst other
                simp only [dite_eq_left place]
                rw [replay_transform_projection506
                    (replayG06DeepArgs499 s c f ctx params ps ls hs)
                    (fun _ d => DeepRead.nominal u known place d),
                  receipt_transform_evaluation506
                    (collectNativeArgumentList505 s f ctx params ps ls hs)
                    (fun _ _ d => DeepRead.nominal u known place d)]
                exact replay_native_argument_forest_has_same_exact_ordered_leaf_evaluation506
                  s c f ctx params ps ls hs
            · simp only [dite_eq_right place]
              split
              · rfl
              · rename_i other seen
                have eq := Option.some.inj (known.symm.trans seen)
                subst other
                simp only [dite_eq_right place]
                rfl
      · simp [replayG06Deep499,collectNativeObligations505,equal,evaluateNativeReceipt506]
termination_by f
decreasing_by all_goals omega

theorem replay_native_argument_forest_has_same_exact_ordered_leaf_evaluation506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (f : Nat) (ctx : Bool) (ps : List Parameter) (code : List Pattern) (lo hi : List (Argument Nat)) :
    (replayG06DeepArgs499 s c f ctx ps code lo hi).map Sigma.fst =
      evaluateNativeReceipt506 s c (collectNativeArgumentList505 s f ctx ps code lo hi) := by
  cases f with
  | zero => rfl
  | succ f =>
    cases ps <;> cases code <;> cases lo <;> cases hi <;> try rfl
    rename_i param ps p code l ls h hs
    simp only [replayG06DeepArgs499,collectNativeArgumentList505,Bind.bind,Option.pure_def]
    rw [replay_concat_projection506
        (replayG06DeepArg499 s c f (childContext ctx param) (effectiveParameter ctx param) p l h)
        (replayG06DeepArgs499 s c f ctx ps code ls hs) (fun _ _ a b => DeepArguments.cons a b),
      receipt_concat_evaluation506
        (collectNativeArgument505 s f (childContext ctx param) (effectiveParameter ctx param) p l h)
        (collectNativeArgumentList505 s f ctx ps code ls hs) (fun _ _ _ a b => DeepArguments.cons a b),
      replay_native_argument_has_same_exact_ordered_leaf_evaluation506 s c f
        (childContext ctx param) (effectiveParameter ctx param) p l h,
      replay_native_argument_forest_has_same_exact_ordered_leaf_evaluation506 s c f ctx ps code ls hs]
termination_by f
decreasing_by all_goals omega

theorem replay_native_argument_has_same_exact_ordered_leaf_evaluation506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (f : Nat) (ctx : Bool) (param : Parameter) (p : Pattern) (lo hi : Argument Nat) :
    (replayG06DeepArg499 s c f ctx param p lo hi).map Sigma.fst =
      evaluateNativeReceipt506 s c (collectNativeArgument505 s f ctx param p lo hi) := by
  cases f with
  | zero => rfl
  | succ f =>
    rcases param with ⟨kind,v⟩
    cases kind with
    | value =>
      cases v with
      | covariant =>
        cases lo <;> cases hi <;> try rfl
        case inl.inr l h => cases l <;> rfl
        case inl.inl l h =>
          cases l <;> cases h <;> try rfl
          case point.point l h =>
            simp only [replayG06DeepArg499,collectNativeArgument505,Bind.bind,Option.pure_def]
            rw [replay_transform_projection506,receipt_transform_evaluation506]
            exact replay_native_fuel_has_same_exact_ordered_leaf_evaluation506 s c f ctx p l h
      | contravariant =>
        cases lo <;> cases hi <;> try rfl
        case inl.inr l h => cases l <;> rfl
        case inl.inl l h =>
          cases l <;> cases h <;> try rfl
          case point.point l h =>
            simp only [replayG06DeepArg499,collectNativeArgument505,Bind.bind,Option.pure_def]
            rw [replay_transform_projection506,receipt_transform_evaluation506]
            exact replay_native_fuel_has_same_exact_ordered_leaf_evaluation506 s c f ctx p h l
      | invariant =>
        cases lo <;> cases hi <;> try rfl
        case inl.inl l h =>
          simp only [replayG06DeepArg499,collectNativeArgument505,Bind.bind,Option.pure_def]
          rw [replay_concat_projection506
              (replayG06Deep499 s c f ctx p l.lower l.upper)
              (replayG06Deep499 s c f ctx p h.lower h.upper)
              (fun _ _ a b => DeepArgument.invariantValue a b),
            receipt_concat_evaluation506
              (collectNativeObligations505 s f ctx p l.lower l.upper)
              (collectNativeObligations505 s f ctx p h.lower h.upper)
              (fun _ _ _ a b => DeepArgument.invariantValue a b),
            replay_native_fuel_has_same_exact_ordered_leaf_evaluation506 s c f ctx p l.lower l.upper,
            replay_native_fuel_has_same_exact_ordered_leaf_evaluation506 s c f ctx p h.lower h.upper]
      | unused =>
        cases lo <;> cases hi <;> try rfl
        case inl.inl l h =>
          by_cases good : pattern s.current.environment p = true
          · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
              NativeBindingObligations505.trivial,good]
          · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,good]
    | row =>
      cases v with
      | covariant =>
        cases p <;> cases lo <;> cases hi <;> try rfl
        case var.inr.inl n l h => cases l <;> rfl
        case var.inr.inr n l h =>
          cases l <;> cases h <;> try rfl
          case point.point l h =>
            by_cases yes : g06RowBinding499 s (c n) l h = true
            · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
                NativeBindingObligations505.single,nativeBindingName504,checkLeafCapture505,yes]
            · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
                NativeBindingObligations505.single,nativeBindingName504,checkLeafCapture505,yes]
      | contravariant =>
        cases p <;> cases lo <;> cases hi <;> try rfl
        case var.inr.inl n l h => cases l <;> rfl
        case var.inr.inr n l h =>
          cases l <;> cases h <;> try rfl
          case point.point l h =>
            by_cases yes : g06RowBinding499 s (c n) h l = true
            · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
                NativeBindingObligations505.single,nativeBindingName504,checkLeafCapture505,yes]
            · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
                NativeBindingObligations505.single,nativeBindingName504,checkLeafCapture505,yes]
      | invariant =>
        cases p <;> cases lo <;> cases hi <;> try rfl
        case var.inr.inr n l h =>
          by_cases a : g06RowBinding499 s (c n) l.lower l.upper = true <;>
            by_cases b : g06RowBinding499 s (c n) h.lower h.upper = true <;>
            simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
              NativeBindingObligations505.double,nativeBindingName504,checkLeafCapture505,a,b]
      | unused =>
        cases lo <;> cases hi <;> try rfl
        case inr.inr l h =>
          by_cases good : pattern s.current.environment p = true
          · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,
              NativeBindingObligations505.trivial,good]
          · simp [replayG06DeepArg499,collectNativeArgument505,evaluateNativeReceipt506,good]

termination_by f
decreasing_by all_goals omega
end

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
