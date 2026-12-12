import Fresh.EffectBlock

/-! An effect method belongs to an act. Support is only an upper bound:
    subtracting a covered operation can leave an empty slot in the row. -/
namespace Fresh.Effect.Dot
variable {n : Nat}

/-- Inspect the remaining occurrences at the selection site. The signed
    position already reflects permissions at every crossed boundary. -/
def parents (x : Groups n) (z : Place n) : List Nat :=
  x.support.filter fun p => (x.slot p).any fun u => decide (∀ i, u.weight i = z p i)

theorem parents_exact (x : Groups n) (z p) :
    p ∈ parents x z ↔ ∃ op, x.Has (origin z.zone ⟨p,op⟩) := by
  simp only [parents,List.mem_filter,List.any_eq_true,decide_eq_true_eq,Groups.Has,
    origin,Place.zone,Occurrence.mark,Mark.mk.injEq,Key.mk.injEq,true_and]
  constructor
  · rintro ⟨_,u,m,h⟩
    exact ⟨u.op,u,m,rfl,funext h⟩
  · rintro ⟨_,u,m,_,h⟩
    exact ⟨x.covered _ _ m,u,m,congrFun h⟩

theorem distinct (x : Groups n) (z) : (parents x z).Nodup :=
  List.Pairwise.filter _ x.unique

theorem merged (x y : Groups n) (z p) :
    p ∈ parents (x.merge y) z ↔ p ∈ parents x z ∨ p ∈ parents y z := by
  simp only [parents_exact,Groups.merge_exact,exists_or]

theorem after_arm (x : Groups n) (z k pat p) :
    p ∈ parents (x.subtract z k pat) z ↔
      ∃ op, x.Has (origin z.zone ⟨p,op⟩) ∧
        (Key.mk p op ≠ k ∨ pat.covers = false) := by
  simp only [parents_exact,Groups.subtract_exact,residual]
  have same (a b : Key) : origin z.zone a = origin z.zone b ↔ a = b :=
    ⟨fun e => congrArg Mark.key e,congrArg _⟩
  simp only [ne_eq,same]

theorem at_home (x : Groups n) (p) :
    p ∈ parents x (home n) ↔ p ∈ Block.visible x.events := by
  rw [parents_exact,Block.visible_exact]
  simp only [Groups.events_exact]
  constructor
  · rintro ⟨op,h⟩
    exact ⟨⟨p,op⟩,h,rfl⟩
  · rintro ⟨⟨p,op⟩,h,rfl⟩
    exact ⟨op,h⟩

theorem hidden_parent (z : Place n) (i : Fin n) (m : Permission) (k : Request)
    (denied : m.admits k.parent = false) :
    k.parent ∉ parents (Groups.one z k) (z.entered i m) := by
  simp only [parents,Groups.one,List.mem_filter,List.any_eq_true,decide_eq_true_eq,
    ↓reduceIte,List.mem_singleton,exists_eq_left]
  intro h
  have eq := h.2 i
  simp [Place.entered,denied] at eq
  omega

end Fresh.Effect.Dot
