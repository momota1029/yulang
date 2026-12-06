import Geometry662

namespace I137Observer662

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

def inHalfOpen (w x : Span) : Bool := decide (w.lo ≤ x.lo ∧ x.lo < w.hi)

def anyNodeAtLevel (w : Span) (kind : Level) : Nat → List Node → Bool
  | 0, _ => false
  | fuel+1, nodes => nodes.any fun
      | .branch k span children => (k == kind && inHalfOpen w span) ||
          anyNodeAtLevel w kind fuel children

/-- An old-style existential probe: both roles occur somewhere on the
physical line, independently of their owners. This bounded form suffices
to test the same direct children that a strong match would use. -/
def weakPair662 (w : Span) (bs : List Binding) : Bool :=
  bs.any (fun b => anyNodeAtLevel w .field 3 b.body) &&
    bs.any (fun b => anyNodeAtLevel w .mlargument 3 b.body)

theorem same_owner_implies_weak662 (w : Span) (bs : List Binding)
    (rs : Option (List Recovery)) (x : Three)
    (checks : compare w bs rs x = true) (bounds : FitsTerminal662 w x) :
    weakPair662 w bs = true := by
  obtain ⟨b,anchor,body,_⟩ := (compare_exact _ _ _ _).mp checks
  have member : b ∈ bs := by
    have h : b ∈ bs.filter (fun v => v.myByte == w.lo) := by rw [anchor]; simp
    exact (List.mem_filter.mp h).1
  obtain ⟨whole,rChildren,fChildren,inner,aChildren,shape⟩ := body
  unfold FitsTerminal662 at bounds
  obtain ⟨left,rng,abut,fld,gap,arg,right⟩ := bounds
  have f : inHalfOpen w x.field = true := by
    unfold inHalfOpen
    apply decide_eq_true
    exact ⟨by omega,by omega⟩
  have a : inHalfOpen w x.arg = true := by
    unfold inHalfOpen
    apply decide_eq_true
    exact ⟨by omega,by omega⟩
  refine Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨b,member,?_⟩,
    List.any_eq_true.mpr ⟨b,member,?_⟩⟩
  · rw [shape]
    simp [anyNodeAtLevel,f]
  · rw [shape]
    simp [anyNodeAtLevel,a]

def splitProbeTarget : Span := ⟨30,69⟩
def splitProbeWanted : Three := ⟨⟨42,47⟩,⟨47,54⟩,⟨60,69⟩⟩

def splitProbeBindings : List Binding :=
  [⟨7,30,[.branch .chain ⟨42,54⟩ [
      .branch .parens ⟨42,47⟩ [], .branch .field ⟨47,54⟩ []]]⟩,
   ⟨8,55,[.branch .chain ⟨60,69⟩ [
      .branch .mlargument ⟨60,69⟩ [
        .branch .chain ⟨60,69⟩ [.branch .parens ⟨60,69⟩ []]]]]⟩]

/-- Synthetic CST countermodel, even with no recovery. Nothing here
alleges that the exact authored Rust control actually emitted this
snapshot; that request is recorded independently. -/
theorem two_owners_counter662 :
    weakPair662 splitProbeTarget splitProbeBindings = true ∧
      ¬ SameOwner splitProbeTarget splitProbeBindings (some []) splitProbeWanted := by
  refine ⟨rfl,?_⟩
  intro strong
  have e := (compare_exact _ _ _ _).mpr strong
  change false = true at e
  contradiction

#print axioms same_owner_implies_weak662
#print axioms two_owners_counter662

end I137Observer662
