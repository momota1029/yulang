import Yulang.GeneralDeclarativeI65I74OriginalG03bAfterReader566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeK2Graph321 (Descends Path aliasView edge_transport)
open GeneralDeclarativeGraphRows321 (observed shapeOf)

theorem exact_edge_at566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e) (e : RawEdge565) :
    ActualAfterEdge565 s e ↔ ∃ i : Nat, g.edges[i]? = some e := by
  rw [←exactEdges e,List.mem_iff_getElem?]

theorem boundWalk_cat566 {g : FreshAfterGraph565} {a b c : Nat} {u v : List Nat}
    (first : ListedBoundWalk565 g a b u) (second : ListedBoundWalk565 g b c v) :
    ListedBoundWalk565 g a c (u++v) := by
  induction first with
  | nil => exact second
  | cons atSlot directed _ ih => exact .cons atSlot directed (ih second)

theorem singleBoundSound566 {s : RawState565} {a b : Nat} {mark : RawMark565}
    (found : ActualAfterEdge565 s ⟨a,b,mark⟩) (directed : IsDirectedBound565 mark) :
    Bound s.normal a b := by
  cases found with
  | interval atRow => exact .interval (List.mem_of_getElem? atRow)
  | comparison atRow => exact .constraint (List.mem_of_getElem? atRow)
  | aliasFwd _ => cases directed
  | aliasBack _ => cases directed
  | structural _ _ _ _ => cases directed

theorem listed_bound_sound566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    {a b : Nat} {wire : List Nat} (listed : ListedBoundWalk565 g a b wire) :
    Bound s.normal a b := by
  induction listed with
  | nil n => exact .refl n
  | cons atSlot directed _ ih =>
    exact .trans (singleBoundSound566 ((exactEdges _).mp (List.mem_of_getElem? atSlot)) directed) ih

theorem listed_bound_complete566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    {a b : Nat} (legacy : Bound s.normal a b) :
    ∃ wire, ListedBoundWalk565 g a b wire := by
  induction legacy with
  | @interval u v atRow =>
    obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp atRow
    obtain ⟨slot,atSlot⟩ := (exact_edge_at566 exactEdges ⟨u,v,.interval i⟩).mp (.interval row)
    exact ⟨[slot], .cons atSlot trivial (.nil v)⟩
  | @constraint u v atRow =>
    obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp atRow
    obtain ⟨slot,atSlot⟩ := (exact_edge_at566 exactEdges ⟨u,v,.comparison i⟩).mp (.comparison row)
    exact ⟨[slot], .cons atSlot trivial (.nil v)⟩
  | refl n => exact ⟨[],.nil n⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u,hu⟩ := ih₁
    obtain ⟨v,hv⟩ := ih₂
    exact ⟨u++v,boundWalk_cat566 hu hv⟩

/-- Directed paths are exactly old Bound, even when they use a single
direction; the alias consumer below must provide the opposite direction. -/
theorem listed_bound_iff566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e) (a b : Nat) :
    (∃ wire, ListedBoundWalk565 g a b wire) ↔ Bound s.normal a b :=
  ⟨fun ⟨_,h⟩ => listed_bound_sound566 exactEdges h,listed_bound_complete566 exactEdges⟩

theorem returnWalk_cat566 {g : FreshAfterGraph565} {a b c : Nat}
    {strict more : Bool} {u v : List ReturnHop565}
    (first : ListedReturnWalk565 g a b strict u) (second : ListedReturnWalk565 g b c more v) :
    ListedReturnWalk565 g a c (strict || more) (u++v) := by
  induction first with
  | nil => exact second
  | alias atSlot _ ih => exact .alias atSlot (ih second)
  | pairedBounds there back _ ih => exact .pairedBounds there back (ih second)
  | structural atSlot _ ih => exact .structural atSlot (ih second)

theorem actualAliasSound566 {s : RawState565} {a b ord : Nat} {back : Bool}
    (found : ActualAfterEdge565 s ⟨a,b,.alias ord back⟩) : GeneralDeclarativeLowerKnown321.Alias s a b := by
  cases found with
  | aliasFwd atRow => exact .forward (List.mem_of_getElem? atRow)
  | aliasBack atRow => exact .backward (List.mem_of_getElem? atRow)

theorem actualStructuralSound566 {s : RawState565} {a b ord j : Nat}
    (found : ActualAfterEdge565 s ⟨a,b,.structural ord j⟩) :
    Descends (aliasView s (observed s)) a b := by
  cases found with
  | structural atRow shape _ slot =>
    exact ⟨_,⟨a,alias_refl a,_,List.mem_of_getElem? atRow,shape⟩,List.mem_of_getElem? slot⟩

theorem legacy_alias_to_wire566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    {a b : Nat} (legacy : GeneralDeclarativeLowerKnown321.Alias s a b) :
    ∃ wire, ListedReturnWalk565 g a b false wire := by
  induction legacy with
  | bounds there back =>
    obtain ⟨d,hd⟩ := listed_bound_complete566 exactEdges there
    obtain ⟨r,hr⟩ := listed_bound_complete566 exactEdges back
    exact ⟨[.pairedBounds d r],.pairedBounds hd hr (.nil _)⟩
  | @forward u v row =>
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp row
    obtain ⟨slot,atSlot⟩ := (exact_edge_at566 exactEdges ⟨u,v,.alias i false⟩).mp (.aliasFwd atRow)
    exact ⟨[.alias slot],.alias atSlot (.nil _)⟩
  | @backward u v row =>
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp row
    obtain ⟨slot,atSlot⟩ := (exact_edge_at566 exactEdges ⟨v,u,.alias i true⟩).mp (.aliasBack atRow)
    exact ⟨[.alias slot],.alias atSlot (.nil _)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u,hu⟩ := ih₁
    obtain ⟨v,hv⟩ := ih₂
    exact ⟨u++v,returnWalk_cat566 hu hv⟩

def LegacyTravel566 (s : RawState565) (a b : Nat) : Bool → Prop
  | false => GeneralDeclarativeLowerKnown321.Alias s a b
  | true => ∃ next last, Descends (aliasView s (observed s)) a next ∧
      Path (aliasView s (observed s)) next last ∧ GeneralDeclarativeLowerKnown321.Alias s last b

theorem legacyTravel_preAlias566 {s : RawState565} {a b c : Nat} {flag : Bool}
    (lead : GeneralDeclarativeLowerKnown321.Alias s a b) (tail : LegacyTravel566 s b c flag) : LegacyTravel566 s a c flag := by
  cases flag
  · exact GeneralDeclarativeLowerKnown321.Alias.trans lead tail
  · obtain ⟨next,last,first,rest,finish⟩ := tail
    exact ⟨next,last,edge_transport lead first,rest,finish⟩

theorem legacyTravel_preStructural566 {s : RawState565} {a b c : Nat} {flag : Bool}
    (lead : Descends (aliasView s (observed s)) a b)
    (tail : LegacyTravel566 s b c flag) : LegacyTravel566 s a c true := by
  cases flag
  · exact ⟨b,b,lead,.refl _,tail⟩
  · obtain ⟨next,last,first,rest,finish⟩ := tail
    exact ⟨b,last,lead,.next first rest,finish⟩

theorem listed_return_sound566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    {a b : Nat} {flag : Bool} {wire : List ReturnHop565}
    (actual : ListedReturnWalk565 g a b flag wire) : LegacyTravel566 s a b flag := by
  induction actual with
  | nil n => exact alias_refl n
  | alias atSlot _ ih =>
    exact legacyTravel_preAlias566 (actualAliasSound566 ((exactEdges _).mp (List.mem_of_getElem? atSlot))) ih
  | pairedBounds there back _ ih =>
    exact legacyTravel_preAlias566
      (.bounds (listed_bound_sound566 exactEdges there) (listed_bound_sound566 exactEdges back)) ih
  | structural atSlot _ ih =>
    exact legacyTravel_preStructural566
      (actualStructuralSound566 ((exactEdges _).mp (List.mem_of_getElem? atSlot))) ih

theorem legacy_descent_to_wire566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    (closed : ClosedOrdinaryPhase565 s) {a b : Nat}
    (legacy : Descends (aliasView s (observed s)) a b) :
    ∃ wire, ListedReturnWalk565 g a b true wire := by
  obtain ⟨shape,⟨owner,visible,code,row,head⟩,child⟩ := legacy
  have good : OrdinaryLiveShape565 shape := by
    rcases closed.equations _ row with ⟨n,bad⟩ | ⟨which,whichHead,ordinary⟩
    · change code = _ at bad
      simp [bad,shapeOf] at head
    · have same := Option.some.inj (head.symm.trans whichHead)
      exact same ▸ ordinary
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp row
  obtain ⟨j,atChild⟩ := List.mem_iff_getElem?.mp child
  obtain ⟨slot,atSlot⟩ :=
    (exact_edge_at566 exactEdges ⟨owner,b,.structural i j⟩).mp (.structural atRow head good atChild)
  obtain ⟨lead,pre⟩ := legacy_alias_to_wire566 exactEdges visible
  exact ⟨lead++[.structural slot],returnWalk_cat566 pre (.structural atSlot (.nil _))⟩

theorem legacy_path_to_wire566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    (closed : ClosedOrdinaryPhase565 s) {a b : Nat}
    (legacy : Path (aliasView s (observed s)) a b) :
    ∃ (flag : Bool) (wire : List ReturnHop565), ListedReturnWalk565 g a b flag wire := by
  induction legacy with
  | refl n => exact ⟨false,[],.nil n⟩
  | next edge _ ih =>
    obtain ⟨u,hu⟩ := legacy_descent_to_wire566 exactEdges closed edge
    obtain ⟨_,v,hv⟩ := ih
    exact ⟨true,u++v,returnWalk_cat566 hu hv⟩

/-- On the normalized ordinary after state, finite checked returns and
legacy K2 have identical roots. A mere cyclic descendant does not suffice. -/
theorem listed_return_cycle_iff566 {s : RawState565} {g : FreshAfterGraph565}
    (exactEdges : ∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e)
    (closed : ClosedOrdinaryPhase565 s) (root : Nat) :
    (∃ wire, ListedReturnWalk565 g root root true wire) ↔ AliasCycle s (observed s) root := by
  constructor
  · rintro ⟨_,h⟩
    exact listed_return_sound566 exactEdges h
  · rintro ⟨next,last,first,path,close⟩
    obtain ⟨u,hu⟩ := legacy_descent_to_wire566 exactEdges closed first
    obtain ⟨_,v,hv⟩ := legacy_path_to_wire566 exactEdges closed path
    obtain ⟨w,hw⟩ := legacy_alias_to_wire566 exactEdges close
    exact ⟨u++v++w,returnWalk_cat566 (returnWalk_cat566 hu hv) hw⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
