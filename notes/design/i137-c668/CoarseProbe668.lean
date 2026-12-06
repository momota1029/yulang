import SourceGate668

namespace Dots.I137.C668
open Dots.I137.C666 OwnerShape HeldRoot
open I137Observer662 (Recovery PhysicalTouch Interferes RecoveryFree)

def historicTail (lo : Nat) (r : Recovery) : Prop :=
  lo ≤ r.extent.lo ∨ lo < r.extent.hi

def historicRecoveryClear (lo : Nat) (rs : List Recovery) : Prop :=
  ∀ r ∈ rs, ¬ historicTail lo r

/-- The C651 audit used a suffix filter, not the new owner-or-touch
filter. For ordered records that cannot reach beyond this precise end,
the suffix filter equals physical interference. -/
theorem historic_tail_eq_touch_inside_end (w : I137Observer662.Span) (r : Recovery)
    (ordered : r.extent.lo ≤ r.extent.hi) (bounded : r.extent.hi ≤ w.hi) :
    historicTail w.lo r ↔ PhysicalTouch w r.extent := by
  unfold historicTail PhysicalTouch
  constructor
  · intro h
    by_cases e : r.extent.lo = r.extent.hi
    · exact Or.inl ⟨e,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  · rintro (⟨_,a,_⟩ | ⟨_,_,b⟩)
    · exact Or.inl a
    · exact Or.inr b

theorem known_supported_recovery_exact (w : I137Observer662.Span) (ord : Nat)
    (rs : List Recovery)
    (forwardAndBounded : ∀ r ∈ rs, r.extent.lo ≤ r.extent.hi ∧ r.extent.hi ≤ w.hi) :
    RecoveryFree (some rs) w ord ↔ historicRecoveryClear w.lo rs ∧
      ∀ r ∈ rs, r.origin ≠ some ord := by
  constructor
  · rintro ⟨rr,eq,safe⟩
    cases eq
    refine ⟨?_,fun r rm owner => safe r rm (Or.inl owner)⟩
    intro r rm old
    have b := forwardAndBounded r rm
    exact safe r rm (Or.inr ((historic_tail_eq_touch_inside_end w r b.1 b.2).mp old))
  · rintro ⟨historical,own⟩
    refine ⟨rs,rfl,?_⟩
    intro r rm e
    rcases e with owner|touch
    · exact own r rm owner
    · have b := forwardAndBounded r rm
      exact historical r rm ((historic_tail_eq_touch_inside_end w r b.1 b.2).mpr touch)

theorem once_past_terminal_end_old_may_be_stricter (lo hi : Nat) (h : lo ≤ hi)
    (ord : Nat) :
    let late : Recovery := ⟨none,⟨hi,hi+1⟩⟩
    historicTail lo late ∧ ¬ Interferes ⟨lo,hi⟩ ord late := by
  simp [historicTail,Interferes,PhysicalTouch,h]

theorem outside_selected_owner_old_may_be_weaker :
    ¬ historicTail 5 ⟨some 3,⟨1,2⟩⟩ ∧ Interferes ⟨5,10⟩ 3 ⟨some 3,⟨1,2⟩⟩ := by
  simp [historicTail,Interferes]

mutual
def descendantSeen (tag : Role) (w : Span) : Tree → Bool
  | .node kind range children =>
    (kind == tag && decide (w.lo ≤ range.lo ∧ range.lo < w.hi)) ||
      forestSeen tag w children
termination_by t => sizeOf t

def forestSeen (tag : Role) (w : Span) : List Tree → Bool
  | [] => false
  | c::cs => descendantSeen tag w c || forestSeen tag w cs
termination_by cs => sizeOf cs
end

theorem forest_sees_member (tag : Role) (w : Span) (trees : List Tree) (t : Tree)
    (member : t ∈ trees) (here : descendantSeen tag w t = true) :
    forestSeen tag w trees = true := by
  induction trees with
  | nil => simp at member
  | cons a as ih =>
    rcases List.mem_cons.mp member with rfl|m
    · simp [forestSeen,here]
    · simp [forestSeen,ih m]

theorem strict_shape_has_both_descendants (owner : Tree) (w : Span) (t : Triple)
    (h : inspect owner w = some t) :
    descendantSeen .field w owner = true ∧ descendantSeen .argument w owner = true := by
  obtain ⟨bs,cs,ins,rs,fs,as,bdy,inside⟩ := (inspect_shape_exact _ _ _).mp h
  let expected : Tree := .node .bindingBody bs [
    .node .chain cs [
      .node .paren t.receiver rs, .node .field t.field fs,
      .node .argument t.argument [.node .chain ins [.node .paren t.argument as]]]]
  have hm : expected ∈ direct owner := bdy.1
  have push (k : Role) (ok : descendantSeen k w expected = true) :
      descendantSeen k w owner = true := by
    cases owner with
    | node k' sp ch =>
      have m : expected ∈ ch := hm
      simp [descendantSeen,forest_sees_member _ _ _ _ m ok]
  obtain ⟨r1,r2,r3,f1,f2,a1,a2⟩ := inside
  have fLow : w.lo ≤ t.field.lo := by omega
  have fHigh : t.field.lo < w.hi := by omega
  have aLow : w.lo ≤ t.argument.lo := by omega
  have aHigh : t.argument.lo < w.hi := by omega
  constructor
  · apply push
    simp [expected,descendantSeen,forestSeen,fLow,fHigh]
  · apply push
    simp [expected,descendantSeen,forestSeen,aLow,aHigh]

def looseSplit : List HeldRoot.Entry :=
  [.node true (.node .other ⟨0,6⟩ [.node .field ⟨4,6⟩ []]),
   .token,
   .node false (.node .other ⟨7,12⟩ [.node .argument ⟨9,12⟩ []])]

def oldLooksLike (tag : Role) (w : Span) (entries : List HeldRoot.Entry) : Bool :=
  entries.any (fun entry => match entry with
    | .token => false
    | .node _ t => descendantSeen tag w t)

theorem loose_pair_cannot_create_same_owner :
    oldLooksLike .field ⟨0,13⟩ looseSplit = true ∧
    oldLooksLike .argument ⟨0,13⟩ looseSplit = true ∧
    HeldRoot.checked looseSplit (some []) ⟨0,13⟩ = none := by
  refine ⟨?_,?_,?_⟩
  · simp [oldLooksLike,looseSplit,descendantSeen,forestSeen]
  · simp [oldLooksLike,looseSplit,descendantSeen,forestSeen]
  · decide

#print axioms historic_tail_eq_touch_inside_end
#print axioms known_supported_recovery_exact
#print axioms once_past_terminal_end_old_may_be_stricter
#print axioms outside_selected_owner_old_may_be_weaker
#print axioms forest_sees_member
#print axioms strict_shape_has_both_descendants
#print axioms loose_pair_cannot_create_same_owner


/-- For the same inspected snapshot, the stronger guard entails the old
coarse signatures *when* the bounded recovery premise is known. The old
published flags do not recover those premises or the held tree. -/
theorem old_projection_of_same_owner (w : Span) (nodes : List HeldRoot.Entry)
    (rs : List Recovery) (t : Triple)
    (spanBounds : ∀ r ∈ rs, r.extent.lo ≤ r.extent.hi ∧ r.extent.hi ≤ w.hi)
    (h : HeldRoot.checked nodes (some rs) w = some t) :
    oldLooksLike .field w nodes = true ∧
    oldLooksLike .argument w nodes = true ∧ historicRecoveryClear w.lo rs := by
  obtain ⟨raw,rank,owner,atNode,_,_,shape,rec⟩ := (HeldRoot.checked_exact _ _ _ _).mp h
  have finds := strict_shape_has_both_descendants _ _ _ (independent_body_intro _ _ _ shape)
  have member : .node true owner ∈ nodes := List.mem_of_getElem? atNode
  have coarse (role : Role) (seen : descendantSeen role w owner = true) :
      oldLooksLike role w nodes = true := by
    apply List.any_eq_true.mpr
    exact ⟨.node true owner,member,seen⟩
  exact ⟨coarse .field finds.1,coarse .argument finds.2,
    ((known_supported_recovery_exact (HeldRoot.observeSpan w) rank rs spanBounds).mp rec).1⟩

#print axioms old_projection_of_same_owner

end Dots.I137.C668
