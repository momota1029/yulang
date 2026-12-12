import Fresh.EffectParents

/-! A symbolic row is indexed by act identity before solving any type
    variables. Each slot contains all of its operation occurrences.
    Two occurrences may have different and still unknown arguments. -/
namespace Fresh.Effect
open Interval.Named (Term)

abbrev Substitution := Interval.Named.Env

structure Request where
  parent : Nat
  args : List Term
  op : Nat
  deriving DecidableEq, Repr

def Request.key (k : Request) : Key := ⟨k.parent,k.op⟩

abbrev Place (n : Nat) := Nat → Fin n → Int

def Place.zone (z : Place n) : Zone n := fun k => z k.parent

def Permission.admits (m : Permission) (p : Nat) :=
  m.allows ⟨p,0⟩

def Place.entered (z : Place n) (i : Fin n) (m : Permission) : Place n :=
  fun p j => if j = i ∧ m.admits p = false then z p j - 1 else z p j

theorem Place.zone_entered (z : Place n) (i : Fin n) (m : Permission) :
    (z.entered i m).zone = enter z.zone i m := by
  funext k j
  have e : m.admits k.parent = m.allows k := m.by_parent rfl
  simp only [zone,entered,enter,e]

structure Occurrence (n : Nat) where
  args : List Term
  op : Nat
  weight : Fin n → Int

def Occurrence.mark (u : Occurrence n) (p : Nat) : Mark n :=
  ⟨⟨p,u.op⟩,u.weight⟩

/-- Record the visible input before a handler computes its residual. -/
structure ArmInput where
  key : Key
  instances : List (List Term)

/-- The support bounds the finite enumeration. The argument to slot
    is the parent alone, even for an open row with distinct variables. -/
structure Groups (n : Nat) where
  support : List Nat
  unique : support.Nodup
  slot : Nat → List (Occurrence n)
  covered : ∀ p u, u ∈ slot p → p ∈ support
  arms : List ArmInput := []

namespace Groups
variable {n : Nat}

def empty : Groups n := ⟨[],.nil,fun _ => [],by simp,[]⟩

def one (z : Place n) (k : Request) : Groups n where
  support := [k.parent]
  unique := by simp
  slot p := if p = k.parent then [⟨k.args,k.op,z p⟩] else []
  covered := by intro p u; split <;> simp_all

def merge (x y : Groups n) : Groups n where
  support := (x.support.filter fun p => decide (p ∉ y.support)) ++ y.support
  unique := by
    refine List.nodup_append.mpr ⟨List.Pairwise.filter _ x.unique,y.unique,?_⟩
    rintro p m _ h rfl
    exact (of_decide_eq_true (List.mem_filter.mp m).2) h
  arms := x.arms ++ y.arms
  slot p := x.slot p ++ y.slot p
  covered := by
    intro p u h
    apply List.mem_append.mpr
    by_cases seen : p ∈ y.support
    · exact .inr seen
    · have left := (List.mem_append.mp h).resolve_right (fun m => seen (y.covered p u m))
      exact .inl (List.mem_filter.mpr ⟨x.covered p u left,decide_eq_true seen⟩)

def Has (x : Groups n) : Row n := fun o =>
  ∃ u ∈ x.slot o.key.parent, u.mark o.key.parent = o

/-- The combined row already has one entry, independently of any
    solution for the variables in the two argument lists. -/
theorem together (z : Place n) (p i j) (xs ys : List Term) :
    let r := (one z ⟨p,xs,i⟩).merge (one z ⟨p,ys,j⟩)
    r.support = [p] ∧ (r.slot p).map Occurrence.args = [xs,ys] := by
  simp [merge,one]

theorem empty_none (o : Mark n) : ¬ (empty.Has o) := by
  simp [empty,Has]

theorem one_exact (z : Place n) (k : Request) (o) :
    (one z k).Has o ↔ o = origin z.zone (k.key) := by
  constructor
  · rintro ⟨u,m,eq⟩
    simp only [one] at m
    split at m
    · rename_i e
      cases List.mem_singleton.mp m
      rw [e] at eq
      exact eq.symm
    · contradiction
  · rintro rfl
    exact ⟨⟨k.args,k.op,z k.parent⟩,by simp [one,origin,Request.key],
      rfl⟩

theorem merge_exact (x y : Groups n) (o) :
    (x.merge y).Has o ↔ x.Has o ∨ y.Has o := by
  simp only [Has,merge,List.mem_append,or_and_right,exists_or]

def events (x : Groups n) : Events n :=
  x.support.flatMap fun p =>
    (x.slot p).map fun u => u.mark p

theorem events_exact (x : Groups n) (o) :
    o ∈ x.events ↔ x.Has o := by
  simp only [events,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨p,_,u,m,rfl⟩; exact ⟨u,m,rfl⟩
  · rintro ⟨u,m,eq⟩; exact ⟨_,x.covered _ _ m,u,m,eq⟩

end Groups
end Fresh.Effect
