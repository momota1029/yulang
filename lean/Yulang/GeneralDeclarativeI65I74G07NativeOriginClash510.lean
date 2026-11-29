import Yulang.GeneralDeclarativeI65I74G07PinnedHeadCapture510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarationPatterns (Pattern normalize normalizeArgs)
open GeneralDeclarativeWhere319 (Capture)

abbrev PresentNativeOrigin510 (s : GeneralDeclarativeI65.State) := {o : Origin // o ∈ s.origins}

def uniquePhysicalAt510 (s : GeneralDeclarativeI65.State) (lower slot : Nat) : Bool :=
  (physicalSources s lower).all (fun x => x == slot)

theorem physical_route_singleton_test_is_exact_with_the_actual_route510
    (s : GeneralDeclarativeI65.State) (lower : Nat) (o : PresentNativeOrigin510 s)
    (route : OriginRoute s o.val lower) :
    uniquePhysicalAt510 s lower o.val.slot = true ↔ SinglePhysical s lower := by
  have contains : o.val.slot ∈ physicalSources s lower :=
    physical_sources_exact.mpr ⟨o.val,o.property,route,rfl⟩
  simp only [uniquePhysicalAt510,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,fun h a ha => h a ha _ contains⟩

def nativeClashAtOrigin510 (s : GeneralDeclarativeI65.State) (a : Capture)
    (wanted : Nat) (ps : List Pattern) (o : PresentNativeOrigin510 s) :
    Option (RigidMismatch s a (.app wanted ps)) :=
  if route : routeMember s a.lower o.val = true then
    if one : uniquePhysicalAt510 s a.lower o.val.slot = true then
      match found : o.val.endpoint with
      | .nominal observed args =>
        if conflict : wanted ≠ observed then
          let path := actual_route_iff.mp route
          some ⟨o.val,o.property,path,(physical_route_singleton_test_is_exact_with_the_actual_route510 _ _ _ path).mp one,
            observed,args,found,wanted,normalizeArgs ps,rfl,conflict⟩
        else none
      | _ => none
    else none
  else none

def findNativeClashAtLower510 (s : GeneralDeclarativeI65.State) (a : Capture)
    (wanted : Nat) (ps : List Pattern) : Option (RigidMismatch s a (.app wanted ps)) :=
  s.origins.attach.findSome? (nativeClashAtOrigin510 s a wanted ps)

theorem finite_native_origin_scan_is_exact_for_the_old_physical_clash510
    (s : GeneralDeclarativeI65.State) (a : Capture) (wanted : Nat) (ps : List Pattern) :
    (findNativeClashAtLower510 s a wanted ps).isSome = true ↔
      Nonempty (RigidMismatch s a (.app wanted ps)) := by
  constructor
  · intro yes
    obtain ⟨got,_⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨got⟩
  · rintro ⟨old⟩
    let o : PresentNativeOrigin510 s := ⟨old.source,old.authoritative⟩
    have route : routeMember s a.lower o.val = true := actual_route_iff.mpr old.atLower
    have one : uniquePhysicalAt510 s a.lower o.val.slot = true :=
      (physical_route_singleton_test_is_exact_with_the_actual_route510 s a.lower o old.atLower).mpr old.unique
    have atHead : o.val.endpoint = .nominal old.observed old.observedArguments := old.observedHead
    have wantedExact : wanted = old.wanted := (Pattern.app.inj old.wantedHead).1
    have conflict : wanted ≠ old.observed := fun same => old.clash (wantedExact.symm.trans same)
    simp only [findNativeClashAtLower510,List.isSome_findSome?,List.any_eq_true]
    refine ⟨o,List.mem_attach ..,?_⟩
    rw [nativeClashAtOrigin510,dite_eq_left route,dite_eq_left one]
    split
    next observed args h =>
      have same := CommonRecursiveNominalIntervals.Endpoint.nominal.inj (h.symm.trans atHead)
      have notSame : wanted ≠ observed := fun eq => conflict (eq.trans same.1)
      simp [notSame]
    next excludes =>
      exact False.elim (excludes _ _ atHead)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
