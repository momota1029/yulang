import Fresh.UnionReturnBridge

/-! An exported enum consumer can be instantiated after its component
    is generalized. Keep closed masks, no graph or scheme closures. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Fresh.Mono (Index)

structure Bits where
  int : Bool
  str : Bool
  bool : Bool
  deriving Repr, DecidableEq

def bitsOf (p : Base → Bool) : Bits := ⟨p .int,p .str,p .bool⟩

def Bits.get (b : Bits) : Base → Bool
  | .int => b.int
  | .str => b.str
  | .bool => b.bool

@[simp] theorem get_bitsOf (p a) : (bitsOf p).get a = p a := by cases a <;> rfl

def Bits.ty (b : Bits) : Ty Base := fun a => b.get a
def blank := bitsOf (fun _ => false)
def Bits.add (x y : Bits) := bitsOf fun a => x.get a || y.get a

/-- Clients supply the public parameters in declaration order.
    Nullary arms receive the private Boolean marker. -/
abbrev Args := Array Bits
def argument (xs : Args) : Nat → Bits
  | 0 => ⟨false,false,true⟩
  | j+1 => xs[j]?.getD blank

abbrev Masks := Index Bits
def mask (out : Masks) (j : Nat) := (out.read j).getD blank
def Contains (out : Masks) (r : Row) := ∀ j, Sub (mask out j).ty (r j)

structure Cell where
  param : Nat
  dest : Option Nat
  upper : Bits
  lower : Bits
  copy : Bool
  deriving Repr

def cell (p : Nat) (j : Option Nat) (q : Scheme Base) : Cell :=
  ⟨p,j,bitsOf q.upper,bitsOf q.lower,q.copy⟩

def result (j : Option Nat) (r : Row) : Ty Base :=
  match j with
  | none => never
  | some i => r i

def Cell.gives (c : Cell) (xs : Args) := bitsOf fun a =>
  c.lower.get a || (c.copy && (argument xs c.param).get a)

def Cell.Accepts (c : Cell) (xs : Args) (r : Row) :=
  Sub (argument xs c.param).ty c.upper.ty ∧ Sub (c.gives xs).ty (result c.dest r)

theorem cell_exact (p j q xs r) :
    (cell p j q).Accepts xs r ↔ q.Offers (argument xs p).ty (result j r) := by
  simp only [Cell.Accepts,Cell.gives,cell,Bits.ty,Sub,get_bitsOf,Bool.or_eq_true,
    Bool.and_eq_true,Scheme.Offers]
  apply and_congr_right'
  constructor
  · intro h
    exact ⟨fun a l => h a (.inl l),fun g a t => h a (.inr ⟨g,t⟩)⟩
  · rintro ⟨l,g⟩ a (h|⟨copy,t⟩)
    · exact l a h
    · exact g copy a t

def Cell.check (c : Cell) (xs : Args) :=
  atoms.all fun a => (!(argument xs c.param).get a || c.upper.get a) &&
    (c.dest.isSome || !(c.gives xs).get a)

def Cell.add (c : Cell) (xs : Args) (out : Masks) :=
  match c.dest with
  | none => out
  | some j => out.write j ((mask out j).add (c.gives xs))

theorem add_eq (t : Masks) (j : Nat) (v : Bits) (r : Row) :
    Contains (t.write j ((mask t j).add v)) r ↔ Contains t r ∧ Sub v.ty (r j) := by
  have changed (a) : (mask (t.write j ((mask t j).add v)) j).ty a ↔
      (mask t j).ty a ∨ v.ty a := by
    simp [mask,Bits.ty,Bits.add]
  constructor
  · intro h
    refine ⟨fun i a m => ?_,fun a m => h j a ((changed a).mpr (.inr m))⟩
    by_cases e : i = j
    · subst i; exact h j a ((changed a).mpr (.inl m))
    · exact h i a (by simpa [mask,e] using m)
  · rintro ⟨left,right⟩ i a m
    by_cases e : i = j
    · subst i; exact ((changed a).mp m).elim (left j a) (right a)
    · exact left i a (by simpa [mask,e] using m)

theorem Cell.step (c : Cell) (xs out r) :
    c.check xs = true ∧ Contains (c.add xs out) r ↔
      c.Accepts xs r ∧ Contains out r := by
  have split : c.check xs = true ↔
      Sub (argument xs c.param).ty c.upper.ty ∧ (c.dest = none → Sub (c.gives xs).ty never) := by
    simp only [check,List.all_eq_true,all,true_implies,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',Sub,Bits.ty,never]
    constructor
    · intro h
      constructor
      · exact fun a t => (h a).1.resolve_left (by simp [t])
      · intro dead a t
        have := (h a).2
        simp [dead,t] at this
    · rintro ⟨h,dead⟩ a
      constructor
      · cases eq : (argument xs c.param).get a
        · exact .inl rfl
        · exact .inr (h a eq)
      · cases eq : c.dest
        · exact .inr (Bool.eq_false_iff.mpr (dead eq a))
        · exact .inl rfl
  rw [split]
  cases e : c.dest <;>
    simp only [Accepts,add,e,result,add_eq,true_implies,reduceCtorEq,
      false_implies,true_and,and_left_comm,and_comm]

end Fresh.Interval.UnionFlow.Returns.Consumer
