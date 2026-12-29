import Std

/- Read positions through the stable order. The callback models the
   same interpolation on either one value or two adjacent values. -/
namespace Positions
variable {α β : Type} (xs : List α) (ids : List Nat)

def gather := ids.map (fun i => xs[i]?)

theorem read (k : Nat) :
    (gather xs ids)[k]?.join = ids[k]?.bind (fun i => xs[i]?) := by
  simp only [gather, List.getElem?_map]
  cases ids[k]? <;> rfl

def pair (f : Option α → Option α → β) (atRank : Nat → Option α) (k : Nat) :=
  f (atRank k) (atRank (k+1))

theorem points (f : Option α → Option α → β) (ranks : List Nat) :
    ranks.map (pair f (fun k => (gather xs ids)[k]?.join)) =
      ranks.map (pair f (fun k => ids[k]?.bind (fun i => xs[i]?))) := by
  simp only [read]

#print axioms read
#print axioms points

end Positions
