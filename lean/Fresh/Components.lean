import Fresh.Horn

namespace Fresh.Components
open Horn

/-- Edges point from the user to the declaration it needs. -/
abbrev Graph := List (Nat × Nat)

def outgoing (g : Graph) : List (Clause Nat) := g.map fun (i, j) => ⟨j, [i]⟩

def reachable (g : Graph) (i : Nat) := close (outgoing g) [i]

def same (g : Graph) (i j : Nat) : Bool :=
  decide (j ∈ reachable g i) && decide (i ∈ reachable g j)

inductive Path (g : Graph) (i : Nat) : Nat → Prop where
  | refl : Path g i i
  | next : Path g i j → (j, k) ∈ g → Path g i k

theorem reach_exact (g i j) : j ∈ reachable g i ↔ Path g i j := by
  constructor
  · apply least (P := Path g i) _ _ j
    · intro r hr pre
      obtain ⟨⟨a,b⟩, mem, rfl⟩ := List.mem_map.mp hr
      exact .next (pre a (by simp)) mem
    · intro a ha; simp at ha; subst a; exact .refl
  · intro h
    induction h with
    | refl => exact keep _ _ (by simp)
    | @next j k _ edge ih =>
      apply closed _ _ ⟨k, [j]⟩ (List.mem_map.mpr ⟨(j,k), edge, rfl⟩)
      simpa [reachable, outgoing] using ih

theorem same_exact (g i j) : same g i j = true ↔ Path g i j ∧ Path g j i := by
  simp [same, reach_exact]

theorem Path.trans {g i j k} (a : Path g i j) (b : Path g j k) : Path g i k := by
  induction b with
  | refl => exact a
  | next _ h ih => exact .next ih h

theorem Path.mono {g h : Graph} {i j} (p : Path g i j) (sub : g ⊆ h) : Path h i j := by
  induction p with
  | refl => exact .refl
  | next _ m ih => exact .next ih (sub m)

theorem insert_path (g : Graph) (u v i j) :
    Path ((u,v)::g) i j ↔ Path g i j ∨ (Path g i u ∧ Path g v j) := by
  constructor
  · intro p
    induction p with
    | refl => exact .inl .refl
    | next _ edge ih =>
      rcases List.mem_cons.mp edge with e | old
      · cases e
        exact .inr ⟨ih.elim id And.left, .refl⟩
      · rcases ih with h | ⟨a,b⟩
        · exact .inl (.next h old)
        · exact .inr ⟨a, .next b old⟩
  · have sub : g ⊆ (u,v)::g := fun _ m => List.mem_cons_of_mem _ m
    rintro (h | ⟨a,b⟩)
    · exact h.mono sub
    · exact (Path.next (a.mono sub) (by simp)).trans (b.mono sub)

/-- The new method edge u → v merges exactly the components along return
    paths v → ... → u into the old component of u. -/
theorem merge_exact (g : Graph) (u v x) :
    same ((u,v)::g) u x = true ↔
      same g u x = true ∨ (Path g v x ∧ Path g x u) := by
  rw [same_exact, same_exact, insert_path, insert_path]
  constructor
  · rintro ⟨a,b⟩
    have back := b.elim id And.left
    exact a.elim (fun h => .inl ⟨h,back⟩) (fun h => .inr ⟨h.2,back⟩)
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨.inl a, .inl b⟩
    · exact ⟨.inr ⟨.refl,a⟩, .inl b⟩

theorem closes_cycle (g : Graph) (u v) :
    same ((u,v)::g) u v = true ↔ Path g v u := by
  rw [merge_exact, same_exact]
  exact ⟨fun h => h.elim And.right And.right, fun h => .inr ⟨.refl, h⟩⟩

end Fresh.Components
