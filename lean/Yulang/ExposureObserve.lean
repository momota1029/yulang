import Yulang.ExposureSparse

/-!
# What a set-building client may observe

Two interfaces may enumerate their results in different orders. This
rule tells the caller exactly when it is safe to share the search.
It applies to a bit set, a union of variable IDs, or several such
outputs at once. It does not justify changing a first-match rule.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Sparse

structure Accumulates {State K : Type} (step : State → Position → State)
    (has : State → K → Prop) (adds : Position → K → Prop) : Prop where
  insert : ∀ s p k, has (step s p) k ↔ has s k ∨ adds p k

variable {State K : Type} {step : State → Position → State}
    {has : State → K → Prop} {adds : Position → K → Prop}
    {g : Layout} {xs : List Nat} {ys : List Position}

theorem Accumulates.fold (a : Accumulates step has adds) (s : State) (k : K) :
    has (ys.foldl step s) k ↔ has s k ∨ ∃ p ∈ ys, adds p k := by
  induction ys generalizing s with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,a.insert,List.mem_cons]
    grind

def Supported (g : Layout) (xs : List Nat) (adds : Position → K → Prop) (k : K) :=
  ∃ p, (∃ s ∈ xs, BoundaryShape.Path
    (BoundaryShape.InterfaceEdge (reference g)) (s,true) p) ∧ adds p k

theorem Report.fold (r : Report g xs ys) (a : Accumulates step has adds)
    (s : State) (k : K) :
    has (ys.foldl step s) k ↔ has s k ∨ Supported g xs adds k := by
  simp only [a.fold,Supported,r.2]

/-- Report membership is independent of whether a request was
duplicated and of the iteration order of map-valued inputs. -/
theorem Report.change {us : List Nat} {zs : List Position} (r : Report g xs ys)
    (r' : Report g us zs) (same : ∀ i, i ∈ xs ↔ i ∈ us) :
    ys.Perm zs := by
  apply Report.perm r
  exact ⟨r'.1, fun x => by simp only [r'.2,same]⟩

theorem Report.unchanged {zs : List Position}
    (r : Report g xs ys) (r' : Report g xs zs)
    (a : Accumulates step has adds) (s : State) (k : K) :
    has (ys.foldl step s) k ↔ has (zs.foldl step s) k :=
  (r.fold a s k).trans (r'.fold a s k).symm

/-- The negative input set used by §4.7 and the scalar method waves. -/
def negative (s : Seen) (p : Position) : Seen :=
  if p.2 then s else s.insert p.1

theorem inputs (r : Report g xs ys) (already : Seen) (k : Nat) :
    k ∈ ys.foldl negative already ↔ k ∈ already ∨ ∃ s ∈ xs, BoundaryShape.Path
      (BoundaryShape.InterfaceEdge (reference g)) (s,true) (k,false) := by
  have a : Accumulates negative (fun t i => i ∈ t) (fun p i => p = (i,false)) := by
    constructor
    rintro t ⟨i,_|_⟩ j <;> simp [negative,or_comm]
  simp only [r.fold a already k,Supported]
  simp

end Yulang.UnifiedInference.SccProjection.Exposure.Sparse
