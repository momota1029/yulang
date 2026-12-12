import Fresh.IntervalPolicy
import Fresh.IntervalLetContext
import Fresh.Components

/-!
One monomorphic group of return slots, including its method bodies.
Copy edges and dot sites come from resolved references. A method is
indexed by its owner and name, never by a solution of its payload.
-/
namespace Fresh.Interval.Method
open Refine (I)
open Named (Term)

structure Site where
  caller : Nat
  recv : Nat
  key : String
  deriving DecidableEq, Repr

structure Member where
  owner : String
  key : String
  target : Nat
  deriving DecidableEq, Repr

structure Block where
  variance : Center.Declarations
  base : Center.System
  copies : Components.Graph
  sites : List Site
  members : List Member
  payload : Nat → Term

namespace Block

def initial (p : Block) : Center.System :=
  p.base ++ p.copies.map fun (i,j) => .le (.var j) (.var i)

/-- A member consumes its declared receiver and supplies the result
    of its target. A recursive call reads the very same return slot. -/
def obligations (p : Block) (s : Site) (m : Member) : Center.System :=
  [.le (.var s.recv) (.app m.owner (p.payload m.target)),
   .le (.var m.target) (.var s.caller)]

def seed (p : Block) := Center.compile p.variance p.initial
def edges (p : Block) (s : Site) (m : Member) :=
  Center.compile p.variance (p.obligations s m)

def lower (g : Constraints) (j : Nat) (k : String) :=
  ∃ a, (I.field k a,I.hole j) ∈ g

def sees (g : Constraints) (j : Nat) (k : String) : Bool :=
  g.any fun e => match e with
    | (.field l _,.hole i) => decide (l = k ∧ i = j)
    | _ => false

theorem sees_exact (g j k) : sees g j k = true ↔ lower g j k := by
  rw [sees,List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,m,h⟩
    cases a <;> cases b <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,m⟩
  · rintro ⟨a,h⟩
    exact ⟨(.field k a,.hole j),h,by simp⟩

def possible (p : Block) (g : Constraints) (s : Site) :=
  (p.members.filter fun m => decide (m.key = s.key) && sees g s.recv m.owner).eraseDups

theorem possible_exact (p g s m) : m ∈ possible p g s ↔
    m ∈ p.members ∧ m.key = s.key ∧ lower g s.recv m.owner := by
  simp [possible,sees_exact]

/-- Two explicit invariant uppers of the same subterm must agree.
    Reflexivity also covers the case of a direct comparison. -/
def agreements (d : Center.Declarations) (g : Constraints) : Constraints :=
  g.flatMap fun (x,a) => g.filterMap fun (y,b) =>
    match a,b with
    | .field k u,.field l v =>
      if x = y ∧ k = l ∧ d k = .invariant then some (.field k u,.field l v) else none
    | _,_ => none

theorem agreements_exact (d g a b) : (a,b) ∈ agreements d g ↔
    ∃ x k u v, a = I.field k u ∧ b = I.field k v ∧ d k = .invariant ∧
      (x,a) ∈ g ∧ (x,b) ∈ g := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,l,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨z,t⟩,r,h⟩ := List.mem_filterMap.mp h
    cases y <;> cases t <;> simp at h
    obtain ⟨⟨rfl,rfl,inv⟩,rfl,rfl⟩ := h
    exact ⟨x,_,_,_,rfl,rfl,inv,l,r⟩
  · rintro ⟨x,k,u,v,rfl,rfl,inv,l,r⟩
    exact List.mem_flatMap.mpr ⟨(x,.field k u),l,
      List.mem_filterMap.mpr ⟨(x,.field k v),r,by simp [inv]⟩⟩

def calls (p : Block) (g : Constraints) :=
  p.sites.flatMap fun s => (p.possible g s).flatMap (p.edges s)

def emit (p : Block) (g : Constraints) := agreements p.variance g ++ p.calls g

def pool (p : Block) := nodes p.seed ++ nodes
  (p.sites.flatMap fun s => p.members.flatMap (p.edges s))

variable {p : Block} {g h : Constraints}

theorem emit_mono (p : Block) (sub : g ⊆ h) : p.emit g ⊆ p.emit h := by
  rintro ⟨a,b⟩ mem
  apply List.mem_append.mpr
  rcases List.mem_append.mp mem with e | e
  · obtain ⟨x,k,u,v,eq,eq',inv,l,r⟩ := (agreements_exact _ _ _ _).mp e
    exact .inl ((agreements_exact _ _ _ _).mpr ⟨x,k,u,v,eq,eq',inv,sub l,sub r⟩)
  · obtain ⟨s,ms,e⟩ := List.mem_flatMap.mp e
    obtain ⟨m,mm,e⟩ := List.mem_flatMap.mp e
    obtain ⟨decl,key,t,lo⟩ := (possible_exact _ _ _ _).mp mm
    exact .inr (List.mem_flatMap.mpr ⟨s,ms,List.mem_flatMap.mpr
      ⟨m,(possible_exact _ _ _ _).mpr ⟨decl,key,t,sub lo⟩,e⟩⟩)

theorem emit_bounded (p : Block) (sub : nodes g ⊆ p.pool) : nodes (p.emit g) ⊆ p.pool := by
  apply Policy.nodes_append
  · intro t mem
    rw [nodes,List.mem_eraseDups,List.mem_flatMap] at mem
    obtain ⟨⟨a,b⟩,e,part⟩ := mem
    obtain ⟨_,_,_,_,_,_,_,l,r⟩ := (agreements_exact _ _ _ _).mp e
    exact sub ((List.mem_append.mp part).elim
      (fun m => below_node (endpoints l).2 m) (fun m => below_node (endpoints r).2 m))
  · intro t mem
    apply List.mem_append_right
    refine Policy.nodes_mono ?_ mem
    intro e h
    obtain ⟨s,ms,h⟩ := List.mem_flatMap.mp h
    obtain ⟨m,mm,h⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨s,ms,List.mem_flatMap.mpr ⟨m,((possible_exact _ _ _ _).mp mm).1,h⟩⟩

def rules (p : Block) : Policy.Rules := ⟨p.pool,p.emit,p.emit_mono,p.emit_bounded⟩
def discover (p : Block) := Policy.run p.rules p.seed

end Block
end Fresh.Interval.Method
