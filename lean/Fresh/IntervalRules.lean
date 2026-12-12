import Fresh.Interval

/-!
Close inequalities under transitivity and constructor decomposition
together. A new bound exposed at a child can connect two more parents.
-/
namespace Fresh.Interval
open Refine Small

def children : I → I → Constraints
  | .field k a, .field l b => if k = l then [(a,b)] else []
  | .arr a b, .arr c d => [(c,a),(b,d)]
  | _, _ => []

structure ClosedGraph (ns : List I) (g : Constraints) : Prop where
  refl : ∀ x ∈ ns, (x,x) ∈ g
  trans : ∀ {x y z}, (x,y) ∈ g → (y,z) ∈ g → (x,z) ∈ g
  down : ∀ {x y}, (x,y) ∈ g → children x y ⊆ g

private theorem children_ok {ρ : Assignment} {x y : I} (sub : Sub (x.read ρ) (y.read ρ)) :
    Satisfies (children x y) ρ := by
  cases x <;> cases y <;> simp [children,Satisfies]
  · rw [I.read,I.read,sub_field] at sub
    simp [sub.1,sub.2]
  · rw [I.read,I.read,sub_arr] at sub
    rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact sub.1
    · exact sub.2

private theorem children_in {cs x y} (mx : x ∈ nodes cs) (my : y ∈ nodes cs)
    {a b} (m : (a,b) ∈ children x y) : a ∈ nodes cs ∧ b ∈ nodes cs := by
  cases x <;> cases y <;> simp [children] at m
  · obtain ⟨_,rfl,rfl⟩ := m
    exact ⟨below_node mx (by simp [parts,self_part]),below_node my (by simp [parts,self_part])⟩
  · rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨below_node my (by simp [parts,self_part]),below_node mx (by simp [parts,self_part])⟩
    · exact ⟨below_node mx (by simp [parts,self_part]),below_node my (by simp [parts,self_part])⟩

/-- Least closure rules. Transitivity includes a comparison between
    every lower and upper bound, including ones exposed by descent. -/
inductive Derived (cs : Constraints) : I → I → Prop where
  | given : (x,y) ∈ cs → Derived cs x y
  | refl : x ∈ nodes cs → Derived cs x x
  | trans : Derived cs x y → Derived cs y z → Derived cs x z
  | down : Derived cs x y → (a,b) ∈ children x y → Derived cs a b

variable {cs : Constraints} {x y : I}

theorem Derived.valid (h : Derived cs x y) : x ∈ nodes cs ∧ y ∈ nodes cs := by
  induction h with
  | given m => exact endpoints m
  | refl m => exact ⟨m,m⟩
  | trans _ _ l r => exact ⟨l.1,r.2⟩
  | down _ m ih => exact children_in ih.1 ih.2 m

theorem Derived.sound (h : Derived cs x y) {ρ} (sat : Satisfies cs ρ) :
    Sub (x.read ρ) (y.read ρ) := by
  induction h with
  | given m => exact sat _ _ m
  | refl => exact .refl _
  | trans _ _ l r => exact sub_trans l r
  | down _ m ih => exact children_ok ih _ _ m

theorem Derived.least (h : Derived cs x y) {g} (closed : ClosedGraph (nodes cs) g)
    (includes : cs ⊆ g) : (x,y) ∈ g := by
  induction h with
  | given m => exact includes m
  | refl m => exact closed.refl _ m
  | trans _ _ l r => exact closed.trans l r
  | down _ m ih => exact closed.down ih m

end Fresh.Interval
