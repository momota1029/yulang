import Fresh.IntervalUnify

/-! A role signature after elaboration. The receiver, when present, is
    an explicit parameter of the method type and the method expression.
    Ordinary role inputs are positional, associated outputs are named. -/
namespace Fresh.Interval.Impl
open Named (Tree Term Value)
open Where (Pattern Rule Source Dictionary Goal)
open Universal (subst names)
deriving instance DecidableEq for Where.Source

inductive Port where
  | input (index : Nat)
  | assoc (key : Nat)
  deriving DecidableEq, Repr

structure Method where
  name : Nat
  ty : Tree Port
  fallback : Option LetPoly.Expr := none

structure Role where
  arity : Nat
  keys : List Nat := []
  methods : List Method

abbrev Signatures := Nat → Role
abbrev Bodies := List (Nat × LetPoly.Expr)

structure Program where
  roles : Signatures
  registry : Where.Registry
  bodies : Nat → Bodies

def Role.declared (r : Role) : Port → Bool
  | .input i => decide (i < r.arity)
  | .assoc k => decide (k ∈ r.keys)

def Role.check (r : Role) :=
  decide r.keys.Nodup && decide (r.methods.map Method.name).Nodup &&
    r.methods.all (fun m => (names m.ty).all r.declared)

def fits (s : Signatures) (p : Pattern) :=
  (s p.role).check && decide (p.args.length = (s p.role).arity)

def available (s : Signatures) (r : Rule) : Source → Bool
  | .input i => decide (i ∈ r.head.variables)
  | .child j k => (r.needs[j]?).any fun p => decide (k ∈ (s p.role).keys)

def layout (s : Signatures) (r : Rule) (bs : Bodies) :=
  let role := s r.head.role
  let keys := r.outputs.map Prod.fst
  let uses := fun a => (names a).all (available s r)
  fits s r.head && r.needs.all (fits s) &&
    decide (bs.map Prod.fst).Nodup &&
    bs.all (fun b => decide (b.1 ∈ role.methods.map Method.name)) &&
    r.equations.all (fun e => uses e.1 && uses e.2) &&
    r.outputs.all (fun x => uses x.2 && decide (x.1 ∈ role.keys)) &&
    role.keys.all (fun k => decide (k ∈ keys))

def Role.Declared (r : Role) : Port → Prop
  | .input i => i < r.arity
  | .assoc k => k ∈ r.keys

def Role.Valid (r : Role) :=
  r.keys.Nodup ∧ (r.methods.map Method.name).Nodup ∧
    ∀ m ∈ r.methods, ∀ x ∈ names m.ty, r.Declared x

def Fits (s : Signatures) (p : Pattern) :=
  (s p.role).Valid ∧ p.args.length = (s p.role).arity

def Available (s : Signatures) (r : Rule) : Source → Prop
  | .input i => i ∈ r.head.variables
  | .child j k => ∃ p, r.needs[j]? = some p ∧ k ∈ (s p.role).keys

def Uses (s : Signatures) (r : Rule) (t : Where.Output) :=
  ∀ x ∈ names t, Available s r x

structure Layout (s : Signatures) (r : Rule) (bs : Bodies) : Prop where
  head : Fits s r.head
  premises : ∀ p ∈ r.needs, Fits s p
  unique : (bs.map Prod.fst).Nodup
  known : ∀ b ∈ bs, b.1 ∈ (s r.head.role).methods.map Method.name
  equations : ∀ e ∈ r.equations, Uses s r e.1 ∧ Uses s r e.2
  outputs : ∀ x ∈ r.outputs, Uses s r x.2 ∧ x.1 ∈ (s r.head.role).keys
  required : ∀ k ∈ (s r.head.role).keys, k ∈ r.outputs.map Prod.fst

theorem Role.declared_exact (r : Role) (p) : r.declared p = true ↔ r.Declared p := by
  cases p <;> simp only [declared,Declared,decide_eq_true_eq]

theorem fits_exact (s p) : fits s p = true ↔ Fits s p := by
  simp only [fits,Fits,Role.check,Role.Valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Role.declared_exact,and_assoc]

theorem available_exact (s r x) : available s r x = true ↔ Available s r x := by
  cases x <;> simp only [available,Available,Option.any_eq_true,decide_eq_true_eq]

theorem layout_exact (s r bs) : layout s r bs = true ↔ Layout s r bs := by
  simp only [layout,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,available_exact,fits_exact,
    and_assoc]
  constructor
  · rintro ⟨h,p,u,k,e,o,m⟩
    exact ⟨h,p,u,k,e,o,m⟩
  · rintro ⟨h,p,u,k,e,o,m⟩
    exact ⟨h,p,u,k,e,o,m⟩

end Fresh.Interval.Impl
