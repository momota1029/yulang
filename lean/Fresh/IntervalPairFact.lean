import Fresh.IntervalPairPeel

/-!
Two sorts of facts over the original subterms. A shared lower
bound is existential. It does not identify the two upper types
unless their common outer constructor is invariant.
-/
namespace Fresh.Interval.Rigid.Pair
open Refine Small

inductive Fact where
  | le (a b : I)
  | joint (a b : I)
  deriving DecidableEq, Repr

def seeds (cs : Constraints) : List Fact :=
  cs.map (fun e => .le e.1 e.2) ++ (nodes cs).flatMap fun a => [.le a a,.joint a a]

def descend (a b : I) : List Fact :=
  match a,b with
  | .field .., .field .. | .arr .., .arr .. | .field .., .arr .. | .arr .., .field .. =>
    [.joint (child false a) (child false b)]
  | _,_ => []

def lock (v : Labels) (a b : I) : List Fact :=
  match a,b with
  | .field k _, .field l _ => if k = l ∧ v k = true then [.le a b] else []
  | _,_ => []

def unary (v : Labels) : Fact → List Fact
  | .le a b => (children a b).map (fun e => .le e.1 e.2)
  | .joint a b => descend a b ++ lock v a b

def combine : Fact → Fact → List Fact
  | .le x y, .le a b => if y = a then [.le x b] else []
  | .le x y, .joint a b =>
    (if x = a then [.joint y b] else []) ++ (if x = b then [.joint a y] else [])
  | _,_ => []

structure Closed (v : Labels) (cs : Constraints) (P : Fact → Prop) : Prop where
  seed : ∀ f ∈ seeds cs, P f
  one : ∀ {f}, P f → ∀ a ∈ unary v f, P a
  two : ∀ {f h}, P f → P h → ∀ a ∈ combine f h, P a

def Inside (cs : Constraints) : Fact → Prop
  | .le a b | .joint a b => a ∈ nodes cs ∧ b ∈ nodes cs

def Holds (v : Labels) (ρ : Assignment) : Fact → Prop
  | .le a b => Le v (a.read ρ) (b.read ρ)
  | .joint a b => ∃ z, Le v z (a.read ρ) ∧ Le v z (b.read ρ)

variable {v : Labels} {cs : Constraints} {a b : I} {f : Fact}

theorem seed_cases (m : f ∈ seeds cs) :
    (∃ x y, (x,y) ∈ cs ∧ f = .le x y) ∨
    ∃ x ∈ nodes cs, f = .le x x ∨ f = .joint x x := by
  rcases List.mem_append.mp m with p|p
  · obtain ⟨⟨x,y⟩,q,rfl⟩ := List.mem_map.mp p
    exact .inl ⟨x,y,q,rfl⟩
  · simpa using Or.inr (List.mem_flatMap.mp p)

theorem descend_mem : f ∈ descend a b ↔
    HasChild a false ∧ HasChild b false ∧ f = .joint (child false a) (child false b) := by
  cases a <;> cases b <;> simp [descend,HasChild]

theorem lock_mem : f ∈ lock v a b ↔
    ∃ k x y, a = .field k x ∧ b = .field k y ∧ v k = true ∧ f = .le a b := by
  cases a <;> cases b <;> simp [lock]
  rw [and_assoc,@eq_comm String]

theorem inside (v cs) : Closed v cs (Inside cs) := by
  constructor
  · intro f m
    rcases seed_cases m with ⟨x,y,e,rfl⟩ | ⟨x,p,rfl|rfl⟩
    · exact endpoints e
    · exact ⟨p,p⟩
    · exact ⟨p,p⟩
  · intro f h t m
    cases f with
    | le a b =>
      obtain ⟨⟨x,y⟩,e,rfl⟩ := List.mem_map.mp m
      have hit := (Derived.down (Derived.given (cs := [(a,b)]) (.head _)) e).valid
      have sub : nodes [(a,b)] ⊆ nodes cs := by
        intro x p
        simp [nodes] at p
        exact p.elim (fun a => below_node h.1 a) (fun b => below_node h.2 b)
      exact ⟨sub hit.1,sub hit.2⟩
    | joint a b =>
      rcases List.mem_append.mp m with l|r
      · obtain ⟨p,q,rfl⟩ := descend_mem.mp l
        have down {z} (t : HasChild z false) : child false z ∈ parts z := by
          cases z <;> simp_all [HasChild,child,parts,self_part]
        exact ⟨below_node h.1 (down p),below_node h.2 (down q)⟩
      · obtain ⟨_,_,_,_,_,_,rfl⟩ := lock_mem.mp r
        exact h
  · intro f h p q t m
    cases f <;> cases h <;> simp [combine] at m
    · rw [m.2]; exact ⟨p.1,q.2⟩
    · rcases m with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact ⟨p.2,q.2⟩
      · exact ⟨q.1,p.2⟩

end Fresh.Interval.Rigid.Pair
