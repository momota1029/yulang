import Fresh.UnionReturnBridge
import Fresh.UnionProjectionScan

/-! An exported enum consumer can be instantiated after its component
    is generalized. Keep closed masks, no graph or scheme closures. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Fresh.Mono (Index)

structure Bits where
  int : Bool
  str : Bool
  bool : Bool
  rat : Bool
  float : Bool
  deriving Repr, DecidableEq

def bitsOf (p : Base → Bool) : Bits := ⟨p .int,p .str,p .bool,p .rat,p .float⟩

def Bits.get (b : Bits) : Base → Bool
  | .int => b.int
  | .str => b.str
  | .bool => b.bool
  | .rat => b.rat
  | .float => b.float

@[simp] theorem get_bitsOf (p a) : (bitsOf p).get a = p a := by cases a <;> rfl

def Bits.ty (b : Bits) : Ty Base := fun a => b.get a
def blank := bitsOf (fun _ => false)
def Bits.add (x y : Bits) := bitsOf fun a => x.get a || y.get a

/-- Clients supply the public parameters in declaration order.
    Nullary arms receive the private Boolean marker. -/
abbrev Args := Array Bits
def argument (xs : Args) : Nat → Bits
  | 0 => bitsOf (· == .bool)
  | j+1 => xs[j]?.getD blank

/-- A bounded implementation of the generic set operations. All
    enumeration of the primitive kinds stays in this adapter. -/
def storage : Projection.Storage Base Bits Bits where
  get := Bits.get
  empty := blank
  add := Bits.add
  permits := Bits.get
  fits := fun v u => atoms.all fun a => !v.get a || u.get a
  absent := fun v => atoms.all fun a => !v.get a
  empty_eq := fun a => get_bitsOf _ a
  add_eq := fun _ _ a => get_bitsOf _ a
  fits_eq := by
    intro x u
    simp only [List.all_eq_true,all,true_implies,Bool.or_eq_true,Bool.not_eq_true']
    exact ⟨fun h a t => (h a).resolve_left (by simp [t]),fun h a => by
      cases e : x.get a
      · exact .inl rfl
      · exact .inr (h a e)⟩
  absent_eq := by simp [List.all_eq_true,all]

abbrev Cell := Projection.Cell Bits Bits
abbrev Masks := Index Bits
abbrev mask := storage.mask
abbrev Contains := storage.Contains
abbrev result := @Projection.result Base

def cell (p : Nat) (j : Option Nat) (q : Scheme Base) : Cell :=
  ⟨p,j,bitsOf q.upper,bitsOf q.lower,q.copy⟩

theorem cell_exact (p j q xs r) :
    storage.Accepts (cell p j q) (argument xs) r ↔
    q.Offers (argument xs p).ty (result j r) := by
  simp only [Projection.Storage.Accepts,Projection.Storage.scheme,cell,Scheme.Offers,Sub,
    storage,Projection.Storage.ty,Bits.ty,get_bitsOf,result]

end Fresh.Interval.UnionFlow.Returns.Consumer
