import Fresh.IntervalOnlineSolver

/-! Relabeling a constraint graph may identify holes, including a
    temporary receiver slot with the variable it aliases. Reflexive
    edges at nodes that disappear need no support in the target. -/
namespace Fresh.Interval.Probe
open Refine (I)
open LetPoly (rename move)

def relabel (f : Nat → Nat) : I → I
  | .hole i => .hole (f i)
  | .any => .any
  | .atom b => .atom b
  | .field k a => .field k (relabel f a)
  | .arr a b => .arr (relabel f a) (relabel f b)

def edges (f : Nat → Nat) (cs : Constraints) :=
  cs.map fun (a,b) => (relabel f a,relabel f b)

theorem lower_move (d f t) :
    Named.lower d (rename f t) = relabel f (Named.lower d t) := by
  induction t with
  | app k a ih => cases h : d k <;> simp [Named.lower,rename,relabel,ih,h]
  | _ => simp_all [Named.lower,rename,relabel]

theorem compile_move (d f cs) :
    Center.compile d (cs.map (move f)) = edges f (Center.compile d cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Center.compile,Named.compile,edges] at ih ⊢
    simp only [List.map_cons,List.flatMap_cons,List.map_append,ih]
    cases c <;> simp [move,Center.expand,lower_move,Named.lower,relabel,Function.comp_def]

variable {cs ds : Constraints} {x y a b : I}

def Related (cs : Constraints) (x y : I) := x = y ∨ Derived cs x y

theorem Related.trans {z} (h : Related cs x y) (k : Related cs y z) :
    Related cs x z := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  exact .inr (h.trans k)

theorem Related.down (h : Related cs x y) (child : (a,b) ∈ children x y) :
    Related cs a b := by
  rcases h with rfl | h
  · cases x <;> simp [children] at child
    · exact .inl (child.1.trans child.2.symm)
    · rcases child with h | h <;> exact .inl (h.1.trans h.2.symm)
  exact .inr (h.down child)

theorem child_map (f) (h : (a,b) ∈ children x y) :
    (relabel f a,relabel f b) ∈ children (relabel f x) (relabel f y) := by
  cases x <;> cases y <;> simp [children] at h
  · obtain ⟨rfl,rfl,rfl⟩ := h; simp [relabel,children]
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [relabel,children]

theorem transport (f) (base : ∀ a b, (a,b) ∈ cs → Related ds (relabel f a) (relabel f b))
    (h : Derived cs x y) : Related ds (relabel f x) (relabel f y) := by
  induction h with
  | given m => exact base _ _ m
  | refl => exact .inl rfl
  | trans _ _ l r => exact l.trans r
  | down _ child ih => exact ih.down (child_map f child)

theorem head_map (f) (base : ∀ a b, (a,b) ∈ cs → Related ds (relabel f a) (relabel f b))
    {i k} (h : Method.Block.lower (saturate cs) i k) :
    Method.Block.lower (saturate ds) (f i) k := by
  obtain ⟨t,e⟩ := h
  rcases transport f base ((saturate_iff ..).mp e) with eq | rel
  · contradiction
  exact ⟨_,(saturate_iff ..).mpr rel⟩

theorem undo {f g : Nat → Nat} (left : ∀ i, g (f i) = i) (x) :
    relabel g (relabel f x) = x := by
  induction x <;> simp_all [relabel]

end Fresh.Interval.Probe
