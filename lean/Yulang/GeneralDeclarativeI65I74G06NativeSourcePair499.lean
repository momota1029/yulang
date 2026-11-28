import Yulang.GeneralDeclarativeI65I74G06OrdinaryHead499
import Yulang.GeneralDeclarativeI65I74RecordRoutedOrigin455

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (Origin OriginRoute ModeWindow)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open CommonRecursiveNominalIntervals (Endpoint)
open RecordTrail455 (checkOriginalRoute original_route_iff_data455)

def G06NativeSourcePair499 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) (lo hi : Origin) : Prop :=
  lo ∈ s.origins ∧ hi ∈ s.origins ∧ OriginRoute s lo a.lower ∧ OriginRoute s hi a.upper ∧
  ∃ name ps before after,
    normalize p = .app name ps ∧ lo.endpoint = .nominal name before ∧ hi.endpoint = .nominal name after

def checkG06NativeEndpoints499 (a : Capture) (s : GeneralDeclarativeI65.State)
    (p : Pattern) (lo hi : Origin) : Bool :=
  match normalize p,lo.endpoint,hi.endpoint with
  | .app key _, .nominal left _, .nominal right _ =>
    decide (left = key ∧ right = key) &&
      (checkOriginalRoute s lo a.lower && checkOriginalRoute s hi a.upper)
  | _,_,_ => false

def readG06NativeSourcePair499 (s : GeneralDeclarativeI65.State)
    (a : Capture) (p : Pattern) (i j : Nat) : Option (Origin × Origin) := do
  let l ← s.origins[i]?
  let h ← s.origins[j]?
  if checkG06NativeEndpoints499 a s p l h then some (l,h) else none

private theorem native_endpoints_exact499 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) (l h : Origin) :
    checkG06NativeEndpoints499 a s p l h = true ↔
      OriginRoute s l a.lower ∧ OriginRoute s h a.upper ∧
        ∃ name ps before after,
          normalize p = .app name ps ∧ l.endpoint = .nominal name before ∧ h.endpoint = .nominal name after := by
  cases root : normalize p <;> cases lo : l.endpoint <;> cases hi : h.endpoint <;>
    simp [checkG06NativeEndpoints499,root,lo,hi,original_route_iff_data455]
  constructor
  · rintro ⟨⟨low,high⟩,routes⟩
    exact ⟨routes.1,routes.2,low,high⟩
  · rintro ⟨lr,hr,e1,e2⟩
    exact ⟨⟨e1,e2⟩,lr,hr⟩

theorem indexed_g06_native_pair_replays_only_the_two_actual_source_endpoints499
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) (lo hi : Origin) :
    (∃ i j, readG06NativeSourcePair499 s a p i j = some (lo,hi)) ↔
      G06NativeSourcePair499 s a p lo hi := by
  constructor
  · rintro ⟨i,j,ok⟩
    cases one : s.origins[i]? with
    | none => simp [readG06NativeSourcePair499,one,Bind.bind,Option.bind] at ok
    | some l =>
      cases two : s.origins[j]? with
      | none => simp [readG06NativeSourcePair499,one,two,Bind.bind,Option.bind] at ok
      | some h =>
        by_cases checked : checkG06NativeEndpoints499 a s p l h = true
        · simp [readG06NativeSourcePair499,one,two,checked,Bind.bind,Option.bind] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨List.mem_of_getElem? one,List.mem_of_getElem? two,(native_endpoints_exact499 _ _ _ _ _).mp checked⟩
        · simp [readG06NativeSourcePair499,one,two,checked,Bind.bind,Option.bind] at ok
  · rintro ⟨one,two,data⟩
    obtain ⟨i,pi⟩ := List.mem_iff_getElem?.mp one
    obtain ⟨j,pj⟩ := List.mem_iff_getElem?.mp two
    have accepted := (native_endpoints_exact499 s a p lo hi).mpr data
    exact ⟨i,j,by simp [readG06NativeSourcePair499,pi,pj,accepted,Bind.bind,Option.bind]⟩

theorem declared_g06_window_has_exact_source_pair_indices499
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern} (w : ModeWindow s a p) :
    ∃ i j, readG06NativeSourcePair499 s a p i j = some (w.lower,w.upper) := by
  apply (indexed_g06_native_pair_replays_only_the_two_actual_source_endpoints499 s a p _ _).mpr
  exact ⟨w.lowerAuthored,w.upperAuthored,w.lo,w.hi,w.name,w.arguments,w.firstArgs,w.lastArgs,
    w.syntaxHead,w.firstHead,w.lastHead⟩

theorem actual_native_pair_keeps_the_two_original_syntax_values_in_every_fit499
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern) (lo hi : Origin)
    (i j : Nat) (seen : readG06NativeSourcePair499 s a p i j = some (lo,hi))
    (m : GeneralDeclarativeI65.Model) (fit : GeneralDeclarativeI65.Fits s m) :
    m.nativeSyntax lo.slot = some lo.endpoint ∧ m.nativeSyntax hi.slot = some hi.endpoint := by
  have actual := (indexed_g06_native_pair_replays_only_the_two_actual_source_endpoints499 s a p lo hi).mp ⟨i,j,seen⟩
  exact ⟨fit.2 lo actual.1,fit.2 hi actual.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
