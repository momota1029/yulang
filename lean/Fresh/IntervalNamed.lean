import Fresh.IntervalSolver

/-!
First-order unary type constructors with declaration-site variance.
The source order is defined directly on nominal trees. Only the
translation to the interval solver uses field labels as head tags.
-/
namespace Fresh.Interval.Named
open Refine Small

inductive Variance where
  | covariant
  | contravariant
  deriving DecidableEq, Repr

abbrev Declarations := String → Variance

inductive Tree (α : Type) where
  | var (i : α)
  | any
  | atom (b : Base)
  | app (name : String) (arg : Tree α)
  | arr (domain result : Tree α)
  deriving Repr, DecidableEq

abbrev Term := Tree Nat
abbrev Value := Tree Empty
abbrev Env := Nat → Value
abbrev Problem := List (Term × Term)

def eval (ρ : Env) : Term → Value
  | .var i => ρ i
  | .any => .any
  | .atom b => .atom b
  | .app k a => .app k (eval ρ a)
  | .arr a b => .arr (eval ρ a) (eval ρ b)

def Le (d : Declarations) : Value → Value → Prop
  | _, .any => True
  | .atom a, .atom b => a = b
  | .app k a, .app l b => k = l ∧ match d k with
    | .covariant => Le d a b
    | .contravariant => Le d b a
  | .arr a b, .arr c e => Le d c a ∧ Le d b e
  | _, _ => False
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp <;> omega

def Satisfies (d : Declarations) (cs : Problem) (ρ : Env) :=
  ∀ a b, (a,b) ∈ cs → Le d (eval ρ a) (eval ρ b)

/-- The extra arrow is internal to the encoding. Its fixed result
    contributes no obligation. The field tag keeps distinct names apart. -/
def encode (d : Declarations) : Value → Input
  | .var i => i.elim
  | .any => .any
  | .atom b => .atom b
  | .app k a => .field k (match d k with
    | .covariant => encode d a
    | .contravariant => .arr (encode d a) .any)
  | .arr a b => .arr (encode d a) (encode d b)

def lower (d : Declarations) : Term → I
  | .var i => .hole i
  | .any => .any
  | .atom b => .atom b
  | .app k a => .field k (match d k with
    | .covariant => lower d a
    | .contravariant => .arr (lower d a) .any)
  | .arr a b => .arr (lower d a) (lower d b)

def compile (d : Declarations) (cs : Problem) : Constraints :=
  cs.map fun (a,b) => (lower d a,lower d b)

/-- The solver ranges over *all* Input trees. In particular a parameter
    can be assigned a tag with an unexpected payload. Retraction must
    preserve comparisons even for those solutions. -/
def decode (d : Declarations) : Input → Value
  | .any => .any
  | .atom b => .atom b
  | .field k a => match d k with
    | .covariant => .app k (decode d a)
    | .contravariant => match a with
      | .arr x _ => .app k (decode d x)
      | _ => .any
  | .arr a b => .arr (decode d a) (decode d b)

theorem decode_field (d k a) : decode d (.field k a) =
    match d k with
    | .covariant => .app k (decode d a)
    | .contravariant => match a with
      | .arr x _ => .app k (decode d x)
      | _ => .any := by cases a <;> simp [decode]

theorem read_encode (d ρ t) : (lower d t).read (encode d ∘ ρ) = encode d (eval ρ t) := by
  induction t with
  | app k a ih => cases h : d k <;> simp [lower,eval,encode,h,I.read,ih]
  | _ => simp_all [lower,eval,encode,I.read]

theorem decode_read (d σ t) : decode d ((lower d t).read σ) = eval (decode d ∘ σ) t := by
  induction t with
  | app k a ih => cases h : d k <;> simp [lower,eval,decode_field,h,I.read,ih]
  | _ => simp_all [lower,eval,decode,I.read]

theorem roundtrip (d x) : decode d (encode d x) = x := by
  induction x with
  | var i => exact i.elim
  | app k a ih => cases h : d k <;> simp [encode,decode_field,h,ih]
  | _ => simp_all [encode,decode]

theorem encode_mono (d : Declarations) {x y} (le : Le d x y) :
    Sub (encode d x) (encode d y) := by
  cases x <;> cases y <;> simp only [Le] at le
  all_goals try contradiction
  all_goals try exact sub_any _
  · subst_vars; exact .refl _
  · rename_i k a l b
    obtain ⟨rfl,eq⟩ := le
    rw [encode,encode,sub_field]
    refine ⟨rfl,?_⟩
    cases h : d k <;> rw [h] at eq
    · exact encode_mono d eq
    · exact (sub_arr _ _ _ _).mpr ⟨encode_mono d eq,.refl _⟩
  · exact (sub_arr _ _ _ _).mpr ⟨encode_mono d le.1,encode_mono d le.2⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Tree.app.sizeOf_spec, Tree.arr.sizeOf_spec] <;> omega

theorem decode_mono (d : Declarations) {x y} (le : Sub x y) :
    Le d (decode d x) (decode d y) := by
  by_cases top : y = .any
  · subst y; simp [decode,Le]
  have shape := (align le top).1
  cases x <;> cases y <;> simp [head] at shape top
  · subst_vars; simp [decode,Le]
  · rename_i k a l b
    subst l
    have sub := ((sub_field _ _ _ _).mp le).2
    rw [decode_field,decode_field]
    cases h : d k with
    | covariant => simp only [Le,h,true_and]; exact decode_mono d sub
    | contravariant =>
      cases b with
      | any | atom | field => simp [Le]
      | arr c e =>
        have rigid := (align sub (by simp)).1
        cases a <;> simp [head] at rigid
        simp only [Le,h,true_and]
        exact decode_mono d ((sub_arr _ _ _ _).mp sub).1
  · obtain ⟨arg,out⟩ := (sub_arr _ _ _ _).mp le
    rw [decode,decode,Le]
    exact ⟨decode_mono d arg,decode_mono d out⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.field.sizeOf_spec,Input.arr.sizeOf_spec] <;> omega

theorem encode_exact (d x y) : Sub (encode d x) (encode d y) ↔ Le d x y := by
  exact ⟨fun h => by simpa only [roundtrip] using decode_mono d h,encode_mono d⟩

end Fresh.Interval.Named
