import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeDemand320 (Demand)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeGraphRows321 (structural shapeOf)
open GeneralDeclarativeK2Graph321 (Descends Path)
open GeneralDeclarativePriority321 (RootRecurs)

namespace IndexedRawCycle496
open GeneralDeclarativeWitnessBound349 (Checked replay check)
open GeneralDeclarativeWitnessCycle350 (Link Hop checksLink checksHop close Wire)

theorem raw_bound_has_the_original_indexed_replay496 {s : State} {a b : Nat}
    (fact : Bound s.normal a b) :
    ∃ w : GeneralDeclarativeWitnessBound349.Path, ∃ x : Checked s,
      replay s w = some x ∧ x.lower = a ∧ x.upper = b := by
  induction fact with
  | refl n => exact ⟨.refl n,⟨n,n,.refl n⟩,rfl,rfl,rfl⟩
  | @interval a b h =>
    obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp h
    exact ⟨.interval i,⟨a,b,.interval h⟩,by simp only [replay]; split <;> simp_all,rfl,rfl⟩
  | @constraint a b h =>
    obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp h
    exact ⟨.constraint i,⟨a,b,.constraint h⟩,by simp only [replay]; split <;> simp_all,rfl,rfl⟩
  | trans _ _ first last =>
    obtain ⟨left,⟨aa,bb,old⟩,atLeft,rfl,rfl⟩ := first
    obtain ⟨right,⟨_,cc,new⟩,atRight,rfl,rfl⟩ := last
    exact ⟨.compose left right,⟨aa,cc,.trans old new⟩,by simp [replay,atLeft,atRight],rfl,rfl⟩

theorem raw_bound_has_checked_wire496 {s : State} {a b : Nat} (fact : Bound s.normal a b) :
    ∃ w, check s a b w = true := by
  obtain ⟨w,x,seen,lo,hi⟩ := raw_bound_has_the_original_indexed_replay496 fact
  exact ⟨w,by simp [check,seen,lo,hi]⟩

theorem raw_alias_has_checked_wire496 {s : State} {a b : Nat} (fact : Alias s a b) :
    ∃ w, checksLink s a b w = true := by
  induction fact with
  | bounds there back =>
    obtain ⟨u,yes⟩ := raw_bound_has_checked_wire496 there
    obtain ⟨v,other⟩ := raw_bound_has_checked_wire496 back
    exact ⟨.bounds ⟨u,v⟩,by simp [checksLink,GeneralDeclarativeWitnessBound349.tied,yes,other]⟩
  | forward row =>
    obtain ⟨i,actual⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.forward i,by simp [checksLink,actual]⟩
  | backward row =>
    obtain ⟨i,actual⟩ := List.mem_iff_getElem?.mp row
    exact ⟨.backward i,by simp [checksLink,actual]⟩
  | @trans a b c _ _ left right =>
    obtain ⟨u,yes⟩ := left
    obtain ⟨v,other⟩ := right
    exact ⟨.compose b u v,by simp [checksLink,yes,other]⟩

theorem raw_structural_hop_has_checked_wire496 {s : State} {a b : Nat}
    (edge : Descends (structural s) a b) :
    ∃ hop : Hop, hop.child = b ∧ checksHop s a hop = true := by
  obtain ⟨shape,⟨owner,alias,exp,seen,decoded⟩,child⟩ := edge
  obtain ⟨i,actual⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨wire,ok⟩ := raw_alias_has_checked_wire496 alias
  exact ⟨⟨i,wire,b⟩,rfl,by simp [checksHop,actual,decoded,ok,child]⟩

theorem raw_structural_path_has_checked_wire496 {s : State} {start stop root : Nat}
    (path : Path (structural s) start stop) (ending : Alias s stop root) :
    ∃ hops : List Hop, ∃ last : Link, close s start root last hops = true := by
  obtain ⟨last,checked⟩ := raw_alias_has_checked_wire496 ending
  have extend (x y : Nat) (tail : Path (structural s) x y) (back : checksLink s y root last = true) :
      ∃ hops, close s x root last hops = true := by
    induction tail with
    | refl => exact ⟨[],back⟩
    | next step _ ih =>
      obtain ⟨hop,rfl,yes⟩ := raw_structural_hop_has_checked_wire496 step
      obtain ⟨rest,done⟩ := ih back
      exact ⟨hop::rest,by simp [close,yes,done]⟩
  obtain ⟨hops,ok⟩ := extend start stop path checked
  exact ⟨hops,last,ok⟩

theorem raw_demand_cycle_has_existing_checked_wire496 {s : State} {d : Demand}
    (actual : RootRecurs s d) :
    ∃ w : Wire, GeneralDeclarativeWitnessCycle350.check s d w = true := by
  obtain ⟨arg,original,first,last,descended,remainder,back⟩ := actual
  obtain ⟨pos,exactArg⟩ := List.mem_iff_getElem?.mp original
  obtain ⟨hop,rfl,firstChecked⟩ := raw_structural_hop_has_checked_wire496 descended
  obtain ⟨rest,closing,tailChecked⟩ := raw_structural_path_has_checked_wire496 remainder back
  exact ⟨⟨pos,hop,rest,closing⟩,by
    simp [GeneralDeclarativeWitnessCycle350.check,exactArg,firstChecked,tailChecked]⟩

theorem exact_raw_cycle_decision_iff_existing_checked_wire496 (s : State) (d : Demand) :
    checkRawDemandCycle496 s d = true ↔
      ∃ w : Wire, GeneralDeclarativeWitnessCycle350.check s d w = true := by
  rw [check_raw_demand_cycle_exact496]
  exact ⟨raw_demand_cycle_has_existing_checked_wire496,
    fun ⟨_,yes⟩ => GeneralDeclarativeWitnessCycle350.rooted yes⟩

end IndexedRawCycle496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414
