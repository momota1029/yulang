import Yulang.ExposureObserve
import Yulang.RegionSwitch

/-!
# Verify a raw discovery log before accepting a projected interface

The input contains the original ports, the repeated roots in push order,
and a possible fast-path flag. Neither the list of predecessor closures
nor the projected interface is used to choose the next visit.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Sparse

open Upper.History (edges_iff)

def isEmpty (g : Layout) := (List.range g.size).all fun i => (read g i).bounds.isEmpty

theorem empty_iff (g : Layout) : isEmpty g ↔ Empty g := by
  simp only [isEmpty,List.all_eq_true,List.mem_range,List.isEmpty_iff,Empty]
  constructor
  · intro inside i
    by_cases h : i < g.size
    · exact inside i h
    · simp [read,h]
  · exact fun h i _ => h i

structure Trial where
  raw : Layout
  skip : Bool
  roots : List Nat
  popped : Nat
  trace : List Nat
  sent : List Position
  writes : Nat

def copyCount (t : Trial) :=
  Region.Switch.allocation (3 * t.raw.size) t.roots.length t.trace.length

def check (t : Trial) :=
  Upper.History.edges (expanded t.raw) &&
  (!t.skip || isEmpty t.raw) &&
  t.roots.all (fun s => decide (s < t.raw.size)) &&
  Region.Replay.check (graph t.raw t.skip) (t.roots.map node) t.popped t.trace &&
  decide (t.sent = t.trace.filterMap observe) && decide (t.writes = copyCount t)

structure Agrees (t : Trial) : Prop where
  graph : Valid t.raw
  shortcut : t.skip = true → Empty t.raw
  bounds : ∀ s ∈ t.roots, s < t.raw.size
  run : Run t.raw t.skip t.roots t.popped t.trace
  reported : t.sent = t.trace.filterMap observe
  copied : t.writes = copyCount t

variable {t : Trial}

theorem accepted_iff : check t ↔ Agrees t := by
  have fast : (!t.skip || isEmpty t.raw) = true ↔ (t.skip = true → Empty t.raw) := by
    cases h : t.skip <;> simp [empty_iff]
  simp only [check,Bool.and_eq_true,edges_iff,← valid_iff,fast,List.all_eq_true,
             decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨ok,shortcut⟩,hs⟩,trace⟩,out⟩,cost⟩
    exact ⟨ok,shortcut,hs,(Region.Replay.check_iff (bounded ok) (starts hs)).mp trace,out,cost⟩
  · rintro ⟨ok,shortcut,hs,run,out,cost⟩
    exact ⟨⟨⟨⟨⟨ok,shortcut⟩,hs⟩,
      (Region.Replay.check_iff (bounded ok) (starts hs)).mpr run⟩,out⟩,cost⟩

theorem verified (pass : check t) :
    Report t.raw t.roots t.sent ∧ t.popped ≤ t.roots.length + entries t.raw := by
  obtain ⟨ok,shortcut,hs,run,sent,_⟩ := accepted_iff.mp pass
  obtain ⟨out,_,limit⟩ := implements ok hs shortcut run
  exact ⟨sent.symm ▸ out,limit⟩

open Region.Switch

/-- The very same replay entails a run of the hybrid data structure
and identifies the exact extra work at its only conversion point. -/
theorem switched (pass : check t) :
    let a := graph t.raw t.skip
    let xs := t.roots.map node
    ∃ c, Loop a (Region.Switch.start a xs) xs.reverse [] t.popped t.trace c ∧
      t.writes = Region.Switch.initial a xs + c ∧ t.writes ≤ (ratio + 1) * (t.roots.length + t.popped) := by
  obtain ⟨ok,_,hs,run,_,paid⟩ := accepted_iff.mp pass
  obtain ⟨c,e⟩ := realize (bounded ok) (fun i m => starts hs i (List.mem_reverse.mp m))
    (start_tracks _ (t.roots.map node)) run
  have same := allocation_eq e
  simp only [graph,Exposure.size,size,List.length_map] at same
  have w := writes e
  have eq := paid.trans same.symm
  exact ⟨c,e,eq,by rw [eq]; simpa only [graph,List.length_map] using w⟩

theorem unique {u : Trial} (a : check t) (b : check u)
    (g : t.raw = u.raw) (skip : t.skip = u.skip) (roots : t.roots = u.roots) :
    t.popped = u.popped ∧ t.trace = u.trace ∧ t.sent = u.sent := by
  have x := accepted_iff.mp a
  have y := accepted_iff.mp b
  have run := x.run
  rw [g,skip,roots] at run
  obtain ⟨n,tr⟩ := Region.Stack.unique run y.run
  exact ⟨n,tr,by rw [x.reported,y.reported,tr]⟩

def checkInputs (t : Trial) (before after : List Nat) :=
  let added := t.sent.filterMap fun (i,b) => if b then none else some i
  check t && Region.Replay.same t.raw.size after (before ++ added)

theorem waited {before after : List Nat} (pass : checkInputs t before after) (k : Nat) :
    k ∈ after ↔ k ∈ before ∨ ∃ s ∈ t.roots, BoundaryShape.Path
      (BoundaryShape.InterfaceEdge (reference t.raw)) (s,true) (k,false) := by
  simp only [checkInputs,Bool.and_eq_true,Region.Replay.same_iff] at pass
  have same := (verified pass.1).1.2 (k,false)
  rw [pass.2.2 k,List.mem_append,← same]
  have negative : k ∈ (t.sent.filterMap fun (i,b) => if b then none else some i) ↔
      (k,false) ∈ t.sent := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨i,_|_⟩,m,h⟩
      · simp at h
        exact h ▸ m
      · contradiction
    · exact fun m => ⟨(k,false),m,rfl⟩
  rw [negative]

open Native (Mode site move column)

theorem address {g : Layout} {i : Nat} (lt : i < g.size) (m : Mode) :
    3*i + column m < 3*g.size := by
  rw [← Native.offset,key_lt]
  cases m <;> exact lt

/-- Only a positive atom emits a from-root action. For a graph
without product bounds the generated code can omit that push. -/
def send (g : Layout) (skip : Bool) (i : Nat) (m : Mode) :=
  if skip && startAt g (site m i) then [] else move g i m

theorem transition (g : Layout) (skip : Bool) (i : Nat) (lt : i < g.size)
    (m : Mode) (stack : List Nat) :
    ((send g skip i m).map key).reverse ++ stack =
      (next (graph g skip) (3*i + column m)).reverse ++ stack := by
  have valid : index (site m i) < g.size := by cases m <;> exact lt
  rw [← Native.offset,graph,Native.adjacent _ i (by simpa) m,
      Native.move_eq,adjacent _ _ _ valid,send,Native.move_eq]

theorem emit (m : Mode) (i : Nat) :
    observe (3*i + column m) =
      if m = .pred then none else some (i,decide (m = .pos)) := by
  rw [← Native.offset,observe,unpack_key]
  cases m <;> rfl

end Yulang.UnifiedInference.SccProjection.Exposure.Sparse
