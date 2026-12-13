import Fresh.UnionInterval

/-! §4.7. One group records occurrences of a single weak argument or
    result after resolving aliases. Equality lives in the interval
    graph. No edge is an evaluation dependency. -/
namespace Fresh.Interval.UnionFlow.WeakCalls

variable {α : Type}
abbrev Groups := List (List Nat)

def star : List Nat → List (Nat × Nat)
  | [] => []
  | i::rest => rest.map (fun j => (i,j))

def ties (gs : Groups) := gs.flatMap star

def attach (p : System α) (gs : Groups) : System α :=
  { p with edges := p.edges ++ ties gs ++ (ties gs).map Prod.swap }

/-- All uses of a weak position share a type. Distinct groups need
    not be disjoint, e.g. in the presence of forwarding. -/
def Shared (gs : Groups) (s : Env α) :=
  ∀ g ∈ gs, ∃ t, ∀ i ∈ g, s i = t

theorem connected (gs : Groups) (s : Env α) :
    Shared gs s ↔ ∀ e ∈ ties gs, s e.1 = s e.2 := by
  constructor
  · intro h e mem
    obtain ⟨g,m,link⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,all⟩ := h g m
    cases g with
    | nil => simp [star] at link
    | cons i js =>
      obtain ⟨j,b,rfl⟩ := List.mem_map.mp link
      exact (all i (by simp)).trans (all j (by simp [b])).symm
  · intro h g m
    cases g with
    | nil => exact ⟨never, by simp⟩
    | cons i js =>
      refine ⟨s i, ?_⟩
      intro j b
      rcases List.mem_cons.mp b with rfl | b
      · rfl
      · exact (h (i,j) (List.mem_flatMap.mpr
          ⟨i::js,m,List.mem_map.mpr ⟨j,b,rfl⟩⟩)).symm

theorem models (p : System α) (gs : Groups) (s : Env α) :
    Models (attach p gs) s ↔ Models p s ∧ Shared gs s := by
  rw [connected]
  constructor
  · intro h
    refine ⟨⟨h.seed,fun e m => h.step e (by simp [attach,m]),h.cap⟩,?_⟩
    intro e m
    have r : e.swap ∈ (ties gs).map Prod.swap := List.mem_map.mpr ⟨e,m,rfl⟩
    exact funext fun a => propext ⟨h.step e (by simp [attach,m]) a,
      h.step e.swap (by simp [attach,r]) a⟩
  · rintro ⟨h,same⟩
    refine ⟨h.seed,?_,h.cap⟩
    intro e m
    rcases List.mem_append.mp m with left | right
    · rcases List.mem_append.mp left with b | b
      · exact h.step e b
      · rw [same e b]
        exact fun _ v => v
    · obtain ⟨f,b,rfl⟩ := List.mem_map.mp right
      change Sub (s f.2) (s f.1)
      rw [same f b]
      exact fun _ v => v

variable [DecidableEq α]

theorem exact (p : System α) (gs : Groups) :
    valid (attach p gs) = true ↔ ∃ s, Models p s ∧ Shared gs s := by
  simp only [accepted,models]

theorem offers (p : System α) (gs : Groups) (ok : valid (attach p gs) = true)
    (arg result : Nat) (x y : Ty α) :
    (project (attach p gs) arg result).Offers x y ↔
      ∃ s, (Models p s ∧ Shared gs s) ∧ Sub x (s arg) ∧ Sub (s result) y := by
  rw [principal ok]
  simp only [Instance,models]

omit [DecidableEq α] in
theorem size (p : System α) (gs : Groups) :
    (attach p gs).edges.length ≤ p.edges.length + 2 * gs.flatten.length := by
  have small : (ties gs).length ≤ gs.flatten.length := by
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih =>
      simp only [ties,List.flatMap_cons,List.flatten_cons,List.length_append]
      apply Nat.add_le_add _ ih
      cases g <;> simp [star]
  simp only [attach,List.length_append,List.length_map,Nat.add_assoc,Nat.two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add small small) _
end Fresh.Interval.UnionFlow.WeakCalls
