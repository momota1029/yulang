import Fresh.UnionReach

/-! A continuation starts strictly after an intercepted operation.
    A second visit to the same site is possible exactly along a cycle.
    Edges are supplied by the script control-flow graph. -/
namespace Fresh.ScriptSuffix
open Components Interval.UnionFlow

def starts (g : Graph) (sites : List Nat) := sites.flatMap (next g)

def after (g : Graph) (sites : List Nat) := reach g (starts g sites)

def Later (g : Graph) (sites : List Nat) (j : Nat) :=
  ∃ i ∈ sites, ∃ k, (i,k) ∈ g ∧ Path g k j

theorem exact (g : Graph) (sites : List Nat) (j : Nat) :
    j ∈ after g sites ↔ Later g sites j := by
  rw [after,path]
  constructor
  · rintro ⟨k,m,p⟩
    obtain ⟨i,s,h⟩ := List.mem_flatMap.mp m
    exact ⟨i,s,k,(mem_next ..).mp h,p⟩
  · rintro ⟨i,s,k,h,p⟩
    exact ⟨k,List.mem_flatMap.mpr ⟨i,s,(mem_next ..).mpr h⟩,p⟩

theorem loop (g : Graph) (i : Nat) :
    i ∈ after g [i] ↔ ∃ k, (i,k) ∈ g ∧ Path g k i := by
  simp [exact,Later]

def row (g : Graph) (sites : List Nat) (requests : List (Nat × Nat)) :=
  let live := after g sites
  (requests.filter (fun q => decide (q.1 ∈ live))).map Prod.snd

theorem residual (g : Graph) (sites : List Nat) (qs : List (Nat × Nat)) (op : Nat) :
    op ∈ row g sites qs ↔ ∃ q ∈ qs, Later g sites q.1 ∧ q.2 = op := by
  simp only [row,List.mem_map,List.mem_filter,decide_eq_true_eq,exact,and_assoc]

theorem cost (g : Graph) (sites : List Nat) :
    (walk g [] (starts g sites)).pops ≤ (starts g sites).length + g.length :=
  linear g _
end Fresh.ScriptSuffix
