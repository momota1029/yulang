import Fresh.IntervalBounds

/-!
Invariant labels on the structural solver's finite trees. A comparison
at such a label identifies the two actual children, even when another
constructor or an arrow occurs inside the child.
-/
namespace Fresh.Interval.Rigid
open Refine Small

abbrev Labels := String → Bool

def test (v : Labels) : Input → Input → Bool
  | _, .any => true
  | .atom a, .atom b => decide (a = b)
  | .field k a, .field l b =>
    decide (k = l) && (if v k then decide (a = b) else test v a b)
  | .arr a b, .arr c d => test v c a && test v b d
  | _, _ => false
termination_by x y => sizeOf x + sizeOf y
decreasing_by all_goals simp <;> omega

abbrev Le (v : Labels) (x y : Input) := test v x y = true
def Sat (v : Labels) (cs : Constraints) (ρ : Assignment) :=
  ∀ a b, (a,b) ∈ cs → Le v (a.read ρ) (b.read ρ)

variable {v : Labels} {x y z : Input} {ρ : Assignment} {cs : Constraints}

theorem refl (v x) : Le v x x := by
  induction x with
  | field k a ih => cases h : v k <;> simp [Le,test,h,ih]
  | _ => simp_all [Le,test]

theorem field (v k l a b) : Le v (.field k a) (.field l b) ↔
    k = l ∧ (if v k then a = b else Le v a b) := by
  cases h : v k <;> simp [Le,test,h]

theorem arrow (v a b c d) : Le v (.arr a b) (.arr c d) ↔ Le v c a ∧ Le v b d := by
  simp [Le,test]

theorem forget {x y : Input} (h : Le v x y) : Sub x y := by
  cases x <;> cases y <;> simp only [Le,test,decide_eq_true_eq,Bool.and_eq_true] at h
  all_goals try contradiction
  all_goals try exact sub_any _
  · subst_vars; exact .refl _
  · refine (sub_field _ _ _ _).mpr ⟨h.1,?_⟩
    have p := h.2
    split at p
    · rw [of_decide_eq_true p]; exact .refl _
    · exact forget p
  · exact (sub_arr _ _ _ _).mpr ⟨forget h.1,forget h.2⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.arr.sizeOf_spec,Input.field.sizeOf_spec] <;> omega

theorem align_le (h : Le v x y) (ne : y ≠ .any) :
    head x = head y ∧ Le v (out x) (out y) ∧ Le v (arg y) (arg x) := by
  have eq := (align (forget h) ne).1
  refine ⟨eq,?_⟩
  cases x <;> cases y <;> simp [head] at eq ne
  · exact ⟨refl _ _,refl _ _⟩
  · refine ⟨?_,refl _ _⟩
    have p := ((field _ _ _ _ _).mp h).2
    split at p
    · subst_vars; exact refl _ _
    · exact p
  · exact ((arrow _ _ _ _ _).mp h).symm

theorem trans {x y z : Input} (h : Le v x y) (p : Le v y z) : Le v x z := by
  by_cases top : z = .any
  · subst z; simp [Le,test]
  have yz := (align_le p top).1
  have live : y ≠ .any := by
    intro e; subst y
    cases z <;> simp [head] at yz top
  have xy := (align_le h live).1
  cases y <;> cases z <;> simp [head] at yz top live
  all_goals cases x <;> simp [head] at xy
  · subst_vars; exact refl _ _
  · subst_vars
    rw [field] at h p ⊢
    refine ⟨rfl,?_⟩
    rename_i b c k a
    cases e : v k <;> simp only [e,Bool.false_eq_true,↓reduceIte] at h p ⊢
    · exact trans h.2 p.2
    · exact h.2.trans p.2
  · rw [arrow] at h p ⊢
    exact ⟨trans p.1 h.1,trans h.2 p.2⟩
termination_by sizeOf x + sizeOf z
decreasing_by all_goals simp_wf; simp_all only [Input.arr.sizeOf_spec,Input.field.sizeOf_spec] <;> omega

theorem antisymm (h : Le v x y) (p : Le v y x) : x = y := by
  have both {a b} (l : Sub a b) (r : Sub b a) : a = b := by
    induction a generalizing b with
    | any =>
      by_cases top : b = .any
      · exact top.symm
      have eq := (align l top).1
      cases b <;> simp [head] at eq top
    | _ =>
      have eq := (align r (by simp)).1
      cases b <;> simp [head] at eq
      all_goals try simp only [sub_arr,sub_field] at l r
      all_goals congr 1 <;> first | exact eq.symm | solve_by_elim [And.left, And.right]
  exact both (forget h) (forget p)

theorem structural (sat : Sat v cs ρ) : Satisfies cs ρ :=
  fun a b m => forget (sat a b m)

private theorem down {x y : I} (h : Le v (x.read ρ) (y.read ρ)) :
    Sat v (children x y) ρ := by
  cases x <;> cases y <;> simp [children,Sat]
  · have p := (align_le h (by simp [I.read])).2.1
    simp [((field _ _ _ _ _).mp h).1]; exact p
  · rw [I.read,I.read,arrow] at h
    rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.1
    · exact h.2

theorem closure (sat : Sat v cs ρ) : Sat v (saturate cs) ρ := by
  intro a b m
  rw [saturate_iff] at m
  induction m with
  | given m => exact sat _ _ m
  | refl => exact refl _ _
  | trans _ _ l r => exact trans l r
  | down _ edge ih => exact down ih _ _ edge

end Fresh.Interval.Rigid
