import Yulang.GeneralDeclarativeI65I74OrdinaryFixedWireFootprint506
import Yulang.GeneralDeclarativeI65I74NativeOriginalFuelBound506
import Yulang.GeneralDeclarativeI65I74MixedNativeFallbackFacts505

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open G06Scope498

/-- Ignore only native Bool checks, not original list alignment or ordinary checks. -/
def checkOrdinaryPartOfMixed506 (s : GeneralDeclarativeI65.State) (c : Nat → Capture) :
    List Capture → List Pattern → List G06HeadWire499 → Bool
  | [], [], [] => true
  | a::as, p::ps, .ordinary w::ws =>
    checkG06MixedHead499 s c a p (.ordinary w) && checkOrdinaryPartOfMixed506 s c as ps ws
  | _::as, _::ps, .native _ _ _::ws => checkOrdinaryPartOfMixed506 s c as ps ws
  | _,_,_ => false

/-- The projections read by just the ordinary half, retaining original authored translation. -/
def ordinaryMixedLookups506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → List G06CaptureLookup506
  | _::as, p::ps, .ordinary w::ws =>
    ordinaryHeadLookups506 (authoredRegistry s.current).constructors
      (interpretation s.current.environment.source.snapshot) p w ++ ordinaryMixedLookups506 s as ps ws
  | _::as, _::ps, .native _ _ _::ws => ordinaryMixedLookups506 s as ps ws
  | _,_,_ => []

theorem ordinary_mixed_part_is_fixed_by_all_ordinary_projections506
    (s : GeneralDeclarativeI65.State) (a b : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (h : CaptureAgree506 a b (ordinaryMixedLookups506 s as ps ws)) :
    checkOrdinaryPartOfMixed506 s a as ps ws = checkOrdinaryPartOfMixed506 s b as ps ws := by
  induction as generalizing ps ws with
  | nil => cases ps <;> cases ws <;> rfl
  | cons arg as ih =>
    cases ps with
    | nil => cases ws <;> rfl
    | cons p ps =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        cases w with
        | native i j f => exact ih ps ws h
        | ordinary w =>
          obtain ⟨front,rest⟩ := capture_agree_parts506 h
          have eq := original_ordinary_head_bool_is_fixed_by_its_projected_lookups506
            s.current.ordinary (authoredRegistry s.current).constructors
            (interpretation s.current.environment.source.snapshot) a b arg p w front
          simp only [checkOrdinaryPartOfMixed506,checkG06MixedHead499,eq,ih ps ws rest]

/-- A sufficient condition on the original replay fuel of every supplied native wire. -/
def mixedNativeFuelSufficient506 : List Pattern → List G06HeadWire499 → Prop
  | [],[] => True
  | _::ps,.ordinary _::ws => mixedNativeFuelSufficient506 ps ws
  | p::ps,.native _ _ f::ws =>
    2*nativePatternMass504 (normalize p)+2 ≤ f ∧ mixedNativeFuelSufficient506 ps ws
  | _,_ => False

private theorem task_at_old_indices_has_the_same_native_origins506
    {s : GeneralDeclarativeI65.State} {arg : Capture} {p : Pattern} {i j : Nat} {t : FixedNativeTask505}
    (atIndex : nativeFixedTaskAtIndices505 s arg p i j = some t) :
    ∃ lo hi, readG06NativeSourcePair499 s arg p i j = some (lo,hi) ∧
      checkG06ModeWindow499 s arg p i j = true ∧ t = ⟨false,normalize p,lo.endpoint,hi.endpoint⟩ := by
  by_cases good : checkG06ModeWindow499 s arg p i j = true
  · cases read : readG06NativeSourcePair499 s arg p i j with
    | none => simp [nativeFixedTaskAtIndices505,good,read] at atIndex
    | some pair =>
      rcases pair with ⟨lo,hi⟩
      exact ⟨lo,hi,rfl,good,by simpa [nativeFixedTaskAtIndices505,good,read] using atIndex.symm⟩
  · simp [nativeFixedTaskAtIndices505,good] at atIndex

/-- The old true mixed Bool supplies both phases with the same original capture.
The forward implication requires no fuel bound. -/
theorem old_mixed_acceptance_splits_with_the_same_capture506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (yes : checkG06MixedHeadList499 s c as ps ws = true) :
    checkOrdinaryPartOfMixed506 s c as ps ws = true ∧
      ∃ ts bs, nativeTasksOfFixedMixedWires505 s as ps ws = some ts ∧
        Nonempty (FixedNativeBundle505 s c ts bs) := by
  induction as generalizing ps ws with
  | nil =>
    cases ps <;> cases ws <;> try contradiction
    exact ⟨rfl,[],[],rfl,⟨.nil⟩⟩
  | cons arg as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨ok,ts,bs,prepared,⟨rest⟩⟩ := ih ps ws tail
        cases w with
        | ordinary w =>
          exact ⟨Bool.and_eq_true_iff.mpr ⟨front,ok⟩,ts,bs,prepared,⟨rest⟩⟩
        | native i j fuel =>
          cases pair : readG06NativeSourcePair499 s arg p i j with
          | none => simp [checkG06MixedHead499,checkG06NativeHead499,pair] at front
          | some pairData =>
            rcases pairData with ⟨lo,hi⟩
            have run : checkG06ModeWindow499 s arg p i j = true ∧
                checkG06Deep499 s c fuel false (normalize p) lo.endpoint hi.endpoint = true := by
              simpa [checkG06MixedHead499,checkG06NativeHead499,pair] using front
            obtain ⟨leaves,⟨d⟩⟩ := checked_g06_native_deep_retains_exact_model_free_binding499 run.2
            let t : FixedNativeTask505 := ⟨false,normalize p,lo.endpoint,hi.endpoint⟩
            refine ⟨ok,t::ts,leaves++bs,?_,⟨.cons (task:=t) d rest⟩⟩
            simp [nativeTasksOfFixedMixedWires505,nativeFixedTaskAtIndices505,run.1,pair,prepared,
              Bind.bind,Option.bind,t]

/-- Both phases suffice on the very same fixed wire when the explicit old fuel
passes the pattern bound, with no changes to the selected old windows. -/
theorem old_mixed_acceptance_recombines_from_its_two_phases506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (fuel : mixedNativeFuelSufficient506 ps ws)
    (ordinary : checkOrdinaryPartOfMixed506 s c as ps ws = true)
    (ts : List FixedNativeTask505) (bs : List GeneralDeclarativeI65.Binding)
    (picked : nativeTasksOfFixedMixedWires505 s as ps ws = some ts)
    (native : FixedNativeBundle505 s c ts bs) :
    checkG06MixedHeadList499 s c as ps ws = true := by
  induction as generalizing ps ws ts bs with
  | nil => cases ps <;> cases ws <;> exact ordinary
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        cases w with
        | ordinary w =>
          obtain ⟨front,rest⟩ := Bool.and_eq_true_iff.mp ordinary
          exact Bool.and_eq_true_iff.mpr ⟨front,ih ps ws fuel rest ts bs picked native⟩
        | native i j f =>
          obtain ⟨enough,suffixFuel⟩ := fuel
          simp only [nativeTasksOfFixedMixedWires505,Bind.bind,Option.bind] at picked
          change (nativeFixedTaskAtIndices505 s a p i j).bind (fun t =>
            (nativeTasksOfFixedMixedWires505 s as ps ws).bind (fun tail => some (t::tail))) = some ts at picked
          obtain ⟨t,chosen,h⟩ := Option.bind_eq_some_iff.mp picked
          cases tail : nativeTasksOfFixedMixedWires505 s as ps ws with
          | none => simp [tail] at h
          | some rest =>
            have eq : t::rest = ts := by simpa [tail] using h
            subst ts
            obtain ⟨lo,hi,orig,win,rfl⟩ := task_at_old_indices_has_the_same_native_origins506 chosen
            cases native with
            | @cons task tail left right head suffix =>
              have headOK := original_native_bool_accepts_at_pattern_bound506 head f enough
              have first : checkG06MixedHead499 s c a p (.native i j f) = true := by
                simpa [checkG06MixedHead499,checkG06NativeHead499,orig,win] using headOK
              exact Bool.and_eq_true_iff.mpr ⟨first,ih ps ws suffixFuel ordinary rest right tail suffix⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
