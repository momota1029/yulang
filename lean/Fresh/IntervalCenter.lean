import Fresh.IntervalRigidBounds
import Fresh.IntervalNamed

/-!
The nominal order on actual types. Use the same open and closed
trees as Named. Only a declaration can introduce an invariant label.
-/
namespace Fresh.Interval.Center
open Named (Tree Value)

inductive Variance where
  | covariant
  | contravariant
  | invariant
  deriving DecidableEq, Repr

abbrev Declarations := String → Variance

def Le (d : Declarations) : Value → Value → Prop
  | _, .any => True
  | .atom a, .atom b => a = b
  | .app k a, .app l b => k = l ∧ match d k with
    | .covariant => Le d a b
    | .contravariant => Le d b a
    | .invariant => a = b
  | .arr a b, .arr c e => Le d c a ∧ Le d b e
  | _, _ => False
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp <;> omega

def direction (d : Declarations) : Named.Declarations := fun k => match d k with
  | .covariant | .invariant => .covariant
  | .contravariant => .contravariant

def fixed (d : Declarations) : Rigid.Labels := fun k => decide (d k = .invariant)

abbrev encode (d : Declarations) := Named.encode (direction d)
abbrev decode (d : Declarations) := Named.decode (direction d)

theorem encode_mono (d : Declarations) {x y} (le : Le d x y) :
    Rigid.Le (fixed d) (encode d x) (encode d y) := by
  cases x <;> cases y <;> simp only [Le] at le
  all_goals try contradiction
  all_goals try exact show Rigid.Le _ _ .any from by simp [Rigid.Le,Rigid.test]
  · subst_vars; exact Rigid.refl _ _
  · rename_i k a l b
    obtain ⟨rfl,p⟩ := le
    rw [encode,Named.encode,Named.encode,Rigid.field]
    refine ⟨rfl,?_⟩
    cases h : d k <;> simp [direction,fixed,h] at p ⊢
    · exact encode_mono d p
    · exact (Rigid.arrow _ _ _ _ _).mpr ⟨encode_mono d p,Rigid.refl _ _⟩
    · rw [p]
  · exact (Rigid.arrow _ _ _ _ _).mpr ⟨encode_mono d le.1,encode_mono d le.2⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Tree.app.sizeOf_spec,Tree.arr.sizeOf_spec] <;> omega

theorem decode_mono (d : Declarations) {x y} (le : Rigid.Le (fixed d) x y) :
    Le d (decode d x) (decode d y) := by
  by_cases top : y = .any
  · subst y; simp [decode,Named.decode,Le]
  have shape := (Rigid.align_le le top).1
  cases x <;> cases y <;> simp [Small.head] at shape top
  · subst_vars; simp [decode,Named.decode,Le]
  · rename_i k a l b
    subst l
    have sub := ((Rigid.field _ _ _ _ _).mp le).2
    rw [decode,Named.decode_field,Named.decode_field]
    cases h : d k <;> simp [fixed,direction,h] at sub ⊢
    · simp only [Le,h,true_and]; exact decode_mono d sub
    · cases b with
      | any | atom | field => simp [Le]
      | arr c e =>
        have rigid := (Rigid.align_le sub (by simp)).1
        cases a <;> simp [Small.head] at rigid
        simp only [Le,h,true_and]
        exact decode_mono d ((Rigid.arrow _ _ _ _ _).mp sub).1
    · simp [Le,h,sub]
  · obtain ⟨arg,out⟩ := (Rigid.arrow _ _ _ _ _).mp le
    rw [decode,Named.decode,Named.decode,Le]
    exact ⟨decode_mono d arg,decode_mono d out⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.field.sizeOf_spec,Input.arr.sizeOf_spec] <;> omega

theorem encode_exact (d x y) : Rigid.Le (fixed d) (encode d x) (encode d y) ↔ Le d x y :=
  ⟨fun h => by simpa only [encode,decode,Named.roundtrip] using decode_mono d h,encode_mono d⟩

variable {d : Declarations} {x y z : Value}

theorem refl (d x) : Le d x x := (encode_exact _ _ _).mp (Rigid.refl _ _)

theorem trans (l : Le d x y) (r : Le d y z) : Le d x z :=
  (encode_exact _ _ _).mp (Rigid.trans (encode_mono _ l) (encode_mono _ r))

theorem antisymm (l : Le d x y) (r : Le d y x) : x = y := by
  have e := Rigid.antisymm (encode_mono _ l) (encode_mono _ r)
  simpa only [decode,encode,Named.roundtrip] using congrArg (decode d) e

def lift (p : Named.Declarations) : Declarations := fun k => match p k with
  | .covariant => .covariant
  | .contravariant => .contravariant

theorem conservative (p x y) : Le (lift p) x y ↔ Named.Le p x y := by
  cases x <;> cases y <;> simp only [Le,Named.Le]
  · rename_i k a l b
    cases e : p k <;> simp [lift,e,conservative p a b,conservative p b a]
  · exact and_congr (conservative p _ _) (conservative p _ _)
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; omega

end Fresh.Interval.Center
