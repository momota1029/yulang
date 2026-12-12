import Fresh.EffectArgsLookup

/-! The argument pattern is checked once, independently of which
    defaults happen to run at an individual call. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args

inductive Annotation where
  | inferred
  | required
  | optional
  deriving DecidableEq

structure Param (A : Type) where
  label : Nat
  input : A
  binder : A
  fallback : Option A := none
  annotation : Annotation := .inferred

abbrev Pattern (A : Type) := List (Param A)
variable {A : Type} {k : Nat}

namespace Param

def Valid (p : Param A) : Prop :=
  match p.annotation with
  | .inferred => True
  | .required => p.fallback = none
  | .optional => p.fallback.isSome = true

def Decl (p : Param A) (le : A → A → Prop) :=
  p.Valid ∧ le p.input p.binder ∧ ∀ d, p.fallback = some d → le d p.binder

def Accepts (p : Param A) (le : A → A → Prop) : Option A → Prop
  | none => p.fallback.isSome = true
  | some v => le v p.input

def check (p : Param (Ref k)) : List (Need k) :=
  let tag := match p.annotation, p.fallback with
    | .required, some _ | .optional, none => Need.fail
    | _, _ => Need.pass
  tag :: .le p.input p.binder ::
    (match p.fallback with
     | none => []
     | some d => [.le d p.binder])

def expect (p : Param (Ref k)) : Option (Ref k) → Need k
  | none => if p.fallback.isSome then .pass else .fail
  | some a => .le a p.input

theorem check_exact (p : Param (Ref k)) (le) :
    (∀ h ∈ p.check, h.Holds le) ↔ p.Decl le := by
  rcases p with ⟨_,_,_,d,ann⟩
  cases d <;> cases ann <;> simp [Decl,Valid,check,Need.Holds]

theorem expect_exact (p : Param (Ref k)) (le a) :
    (p.expect a).Holds le ↔ p.Accepts le a := by
  cases a with
  | some => rfl
  | none => cases h : p.fallback <;> simp [expect,Accepts,h,Need.Holds]

end Param

namespace Pattern

def optional (ps : Pattern A) := ps.all fun p => p.fallback.isSome

def Admits (ps : Pattern A) (le : A → A → Prop) (r : Row A) :=
  ∀ p ∈ ps, p.Accepts le (r p.label)

theorem empty_exact (ps : Pattern A) (le : A → A → Prop) :
    optional ps = true ↔ Admits ps le empty := by
  rw [optional,List.all_eq_true]
  rfl

def Typing (ps : Pattern A) (le : A → A → Prop) (src : Shape A) :=
  (∀ p ∈ ps, p.Decl le) ∧ ∀ r, src.Has r → Admits ps le r

def generate (ps : Pattern (Ref k)) (src : Shape (Ref k)) : List (Need k) :=
  ps.flatMap Param.check ++
    ps.flatMap fun p => (src.choices p.label).map p.expect

theorem exact (ps : Pattern (Ref k)) (src le) :
    (∀ h ∈ generate ps src, h.Holds le) ↔ Typing ps le src := by
  simp only [generate,List.forall_mem_append,List.forall_mem_flatMap,Param.check_exact,
    List.forall_mem_map,Param.expect_exact,Typing,Admits]
  apply and_congr_right'
  constructor
  · exact fun all r h p m => all p m _ ((src.exact _ _).mpr ⟨r,h,rfl⟩)
  · intro all p m v mem
    obtain ⟨r,h,rfl⟩ := (src.exact _ _).mp mem
    exact all r h p m

theorem default_exact (x : Nat) (a b c : A) (le : A → A → Prop) :
    (Param.Decl ⟨x,a,c,some b,.inferred⟩ le) ↔ le a c ∧ le b c := by
  simp [Param.Decl,Param.Valid]

end Pattern
end Fresh.Effect.Branch.Regular.Nested.Args
