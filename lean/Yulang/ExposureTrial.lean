import Yulang.ExposureObserve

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

def check (t : Trial) :=
  Upper.History.edges (expanded t.raw) &&
  (!t.skip || isEmpty t.raw) &&
  t.roots.all (fun s => decide (s < t.raw.size)) &&
  decide (t.popped = cost t.raw t.skip t.roots) &&
  decide (t.trace = visits t.raw t.skip t.roots) &&
  decide (t.sent = t.trace.filterMap observe)

structure Agrees (t : Trial) : Prop where
  graph : Valid t.raw
  shortcut : t.skip = true → Empty t.raw
  bounds : ∀ s ∈ t.roots, s < t.raw.size
  run : Run t.raw t.skip t.roots t.popped t.trace
  reported : t.sent = t.trace.filterMap observe

variable {t : Trial}

theorem accepted_iff : check t ↔ Agrees t := by
  have fast : (!t.skip || isEmpty t.raw) = true ↔ (t.skip = true → Empty t.raw) := by
    cases h : t.skip <;> simp [empty_iff]
  simp only [check,Bool.and_eq_true,edges_iff,← valid_iff,fast,List.all_eq_true,
             decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨ok,shortcut⟩,hs⟩,n⟩,trace⟩,out⟩
    exact ⟨ok,shortcut,hs,(trace_iff ok hs).mpr ⟨n,trace⟩,out⟩
  · rintro ⟨ok,shortcut,hs,run,out⟩
    obtain ⟨n,trace⟩ := (trace_iff ok hs).mp run
    exact ⟨⟨⟨⟨⟨ok,shortcut⟩,hs⟩,n⟩,trace⟩,out⟩

theorem verified (pass : check t) :
    Report t.raw t.roots t.sent ∧ t.popped ≤ t.roots.length + entries t.raw := by
  obtain ⟨ok,shortcut,hs,run,sent⟩ := accepted_iff.mp pass
  obtain ⟨out,_,limit⟩ := implements ok hs shortcut run
  exact ⟨sent.symm ▸ out,limit⟩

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
  let computed := t.sent.foldl negative (Std.HashSet.ofList before)
  check t && after.all computed.contains && computed.toList.all (Std.HashSet.ofList after).contains

theorem waited {before after : List Nat} (pass : checkInputs t before after) (k : Nat) :
    k ∈ after ↔ k ∈ before ∨ ∃ s ∈ t.roots, BoundaryShape.Path
      (BoundaryShape.InterfaceEdge (reference t.raw)) (s,true) (k,false) := by
  simp only [checkInputs,Bool.and_eq_true,List.all_eq_true,Std.HashSet.contains_iff_mem,
    Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem] at pass
  have h := (verified pass.1.1).1
  have same := inputs h (Std.HashSet.ofList before) k
  simp only [Std.HashSet.mem_ofList,List.contains_iff_mem] at same
  exact Iff.trans ⟨pass.1.2 k,pass.2 k⟩ same

end Yulang.UnifiedInference.SccProjection.Exposure.Sparse
