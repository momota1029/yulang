import Yulang.GeneralDeclarativeI65I74I107PairedSourceCentreRead555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeHead320 (Equation State)
open GeneralDeclarativeI65.I72.NestedInvariant440 (rawNominal)

def checkSameRawKey555 (a b : Equation) : Bool :=
  match readUnaryEquation555 a,readUnaryEquation555 b with
  | some (root,key,child),some (root',key',child') =>
      if root = root' ∧ key = key' then decide (child = child') else true
  | _,_ => true

def isDeterministicOnWrittenUnarySteps555 (s : State) : Bool :=
  s.equations.all (fun a => s.equations.all (checkSameRawKey555 a))

theorem verified_unary_key_determinacy_compares_only_physically_recorded_children555
    (s : State) (ok : isDeterministicOnWrittenUnarySteps555 s = true)
    {here tag c d x y : Nat}
    (atX : s.equations[x]? = some (rawNominal here tag c))
    (atY : s.equations[y]? = some (rawNominal here tag d)) :
    c = d := by
  unfold isDeterministicOnWrittenUnarySteps555 at ok
  have one := List.all_eq_true.mp ok _ (List.mem_of_getElem? atX)
  have two := List.all_eq_true.mp one _ (List.mem_of_getElem? atY)
  simpa [checkSameRawKey555,readUnaryEquation555,rawNominal] using two

theorem passing_ordinal_paths_for_the_same_written_pattern_cannot_disagree_under_raw_determinacy555
    {s : State} (ok : isDeterministicOnWrittenUnarySteps555 s = true)
    {here : Nat} {keys left right : List Nat} {a b : Nat}
    (first : HasRawCentrePath555 s here keys left a)
    (second : HasRawCentrePath555 s here keys right b) : a = b := by
  induction first generalizing right b with
  | endAt => cases second; rfl
  | @descend here key child keys j js a1 atRow tail ih =>
    cases second with
    | descend other later =>
      have eq := verified_unary_key_determinacy_compares_only_physically_recorded_children555 s ok atRow other
      cases eq
      exact ih later

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

theorem the_original_six_raw_rows_leave_no_alternative_centre_on_a_successful_ordinal_route555
    (left right : List Nat) (binder centre : Nat)
    (found : IsPairedRawCentre555 s root decl 0 left right binder centre) :
    binder = 8 ∧ centre = 35 := by
  obtain ⟨arg,head,keys,haveArg,haveHead,haveKeys,haveLeft,haveRight⟩ := found
  have argEq : arg = asked := Option.some.inj (haveArg.symm.trans rfl)
  have headEq : head = pat := Option.some.inj (haveHead.symm.trans rfl)
  subst arg
  subst head
  have keyEq : (keys,binder) = ([21,20,42],8) := Option.some.inj (haveKeys.symm.trans rfl)
  have bk := congrArg Prod.snd keyEq
  have ks := congrArg Prod.fst keyEq
  change keys = [21,20,42] at ks
  subst keys
  have actual : HasRawCentrePath555 raw asked.lower [21,20,42] [0,1,2] 35 :=
    (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mp (by decide +kernel)
  exact ⟨bk,passing_ordinal_paths_for_the_same_written_pattern_cannot_disagree_under_raw_determinacy555
    (by decide +kernel) haveLeft actual⟩

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
