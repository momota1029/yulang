import Fresh.IntervalStack

/-!
Store the two adjacency lists in processing order. The done list is
a reverse trace of pops. Only the proof looks through the trace.
-/
namespace Fresh.Interval.Indexed
open Refine

structure Graph where
  lower : I → List I
  upper : I → List I
  done : Constraints

def Graph.fire (g : Graph) (x y : I) : Constraints :=
  children x y ++ (g.lower x).map (·,y) ++ (g.upper y).map (x,·)

def row (f : I → List I) (i j k : I) :=
  if k = i then f k ++ [j] else f k

def Graph.add (g : Graph) (x y : I) : Graph :=
  ⟨row g.lower y x,row g.upper x y,(x,y)::g.done⟩

structure Rows (g : Graph) : Prop where
  lo : ∀ x y, x ∈ g.lower y ↔ (x,y) ∈ g.done
  hi : ∀ x y, y ∈ g.upper x ↔ (x,y) ∈ g.done
  incoming : ∀ y, (g.lower y).length = (g.done.filter fun e => decide (e.2 = y)).length
  unique : ∀ x, (g.upper x).Nodup
  uniqueLower : ∀ y, (g.lower y).Nodup
  nodup : g.done.Nodup

variable {g : Graph} {x y : I}

private theorem row_unique {f : I → List I} (nd : ∀ x, (f x).Nodup) (miss : y ∉ f x) :
    ∀ z, (row f x y z).Nodup := by
  intro z
  by_cases eq : z = x
  · subst z
    simp only [row,↓reduceIte,List.nodup_append]
    refine ⟨nd x,by simp,?_⟩
    intro a ha b hb e
    rw [List.mem_singleton.mp hb] at e
    exact miss (e ▸ ha)
  · simp [row,eq,nd]

theorem Rows.add (v : Rows g) (fresh : (x,y) ∉ g.done) : Rows (g.add x y) := by
  refine ⟨?_,?_,?_,row_unique v.unique (fun h => fresh ((v.hi x y).mp h)),
    row_unique v.uniqueLower (fun h => fresh ((v.lo x y).mp h)),
    List.nodup_cons.mpr ⟨fresh,v.nodup⟩⟩
  · intro a b
    by_cases eq : b = y <;> simp [Graph.add,row,eq,v.lo,or_comm]
  · intro a b
    by_cases eq : a = x <;> simp [Graph.add,row,eq,v.hi,or_comm]
  · intro b
    by_cases eq : b = y
    · subst b; simp [Graph.add,row,v.incoming]
    · simp [Graph.add,row,eq,Ne.symm eq,v.incoming]

theorem Rows.fire (v : Rows g) (x y a b : I) : (a,b) ∈ g.fire x y ↔
    (a,b) ∈ children x y ∨ ((a,x) ∈ g.done ∧ b = y) ∨ (a = x ∧ (y,b) ∈ g.done) := by
  simp [Graph.fire,v.lo,v.hi,and_assoc,and_comm]
  simp only [eq_comm]

/-- Each possible join of two stored edges is charged to the first edge
    of the path, irrespective of their order of processing. -/
def volume (upper : I → List I) : Constraints → Nat
  | [] => 0
  | (a,b)::es => (children a b).length + (upper b).length + volume upper es

private theorem grow (f : I → List I) (x y : I) (es : Constraints) :
    volume (row f x y) es =
      volume f es + (es.filter fun e => decide (e.2 = x)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [volume,volume,ih]
    by_cases eq : b = x <;> simp [row,eq] <;> omega

theorem Rows.cost (v : Rows g) (ne : x ≠ y) :
    volume (g.add x y).upper (g.add x y).done =
      volume g.upper g.done + (g.fire x y).length := by
  simp only [Graph.add,volume,grow,Graph.fire,List.length_append,List.length_map]
  simp [Ne.symm ne,← v.incoming]
  omega

end Fresh.Interval.Indexed
