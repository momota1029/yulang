import Yulang.I145ParametricApplyC697

/-! Data for a syntax-directed readback preview. The finite internal ledger
is separate from the existing CompTerm. Emission failure is not rejection.
The program points for newly quantified computations are independent of
the rigid names of operation occurrences and external family centres. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (typeSlots rowSlots cleanCode)

inductive Atom (n : Nat) where
  | center (index : Fin n)
  | localSlot (index : Nat)
  deriving DecidableEq, Repr

abbrev Name n := Named.Slot (Atom n)
abbrev Code n := CompTerm (Name n)
abbrev Ty n := TyTerm (Name n)
abbrev Row n := RowTerm (Name n)

def localName {n : Nat} (i : Nat) : Name n := .parameter (.localSlot i)
def centerName {n : Nat} (i : Fin n) : Name n := .parameter (.center i)
def sameBase (a b : Inference.Base) : Bool := decide (a = b)

def eqRow [DecidableEq α] : RowTerm α → RowTerm α → Bool
  | .empty, .empty => true
  | .var a, .var b => decide (a = b)
  | .join a b, .join c d => eqRow a c && eqRow b d
  | _, _ => false

def eqTy [DecidableEq α] : TyTerm α → TyTerm α → Bool
  | .var a, .var b => decide (a = b)
  | .base a, .base b => sameBase a b
  | .top, .top | .bottom, .bottom | .exactEmpty, .exactEmpty | .emptyRecord, .emptyRecord => true
  | .pair a b, .pair c d | .union a b, .union c d | .inter a b, .inter c d =>
      eqTy a c && eqTy b d
  | .variant i x, .variant j y | .required i x, .required j y =>
      (i == j) && eqTy x y
  | .record i a b, .record j c d | .recordDefault i a b, .recordDefault j c d =>
      (i == j) && eqTy a c && eqTy b d
  | .arrow a r b s, .arrow c u d v => eqTy a c && eqRow r u && eqTy b d && eqRow s v
  | _, _ => false

def join : Row n → Row n → Row n
  | .empty, x | x, .empty => x
  | a,b => if eqRow a b then a else .join a b

def merge (a b : Ty n) : Ty n := if eqTy a b then a else .union a b

def meet (a b : Ty n) : Ty n :=
  match a,b with
  | .top,x | x,.top => x
  | a,b => if eqTy a b then a else .inter a b

inductive Need (n : Nat) where
  | val (lower upper : Ty n)
  | eff (lower upper : Row n)
  deriving Repr

def Need.names : Need n → List (Name n)
  | .val a b => typeSlots a ++ typeSlots b
  | .eff a b => rowSlots a ++ rowSlots b

def Need.rename (f : Name n → Name n) : Need n → Need n
  | .val a b => .val (a.rename f) (b.rename f)
  | .eff a b => .eff (a.rename f) (b.rename f)

def Need.trivial : Need n → Bool
  | .val a b =>
    match a,b with
    | .bottom,_ | _,.top | .exactEmpty,.emptyRecord => true
    | a,b => eqTy a b
  | .eff a b =>
    match a with
    | .empty => true
    | a => eqRow a b

def select (k : Name n) (x : Code n) (j : Name n) : Code n :=
  if j = k then x else .var j

structure Frame (n : Nat) where
  argName : Name n
  valBounds : List (Ty n)
  pureArg : Bool
  body : Code n
  deriving Repr

structure Step (n : Nat) where
  code : Code n
  needs : List (Need n) := []
  frame : Option (Frame n) := none
  deriving Repr

def Frame.rename (f : Name n → Name n) (a : Frame n) : Frame n :=
  ⟨f a.argName,a.valBounds.map (TyTerm.rename f),a.pureArg,a.body.rename f⟩

def Step.rename (f : Name n → Name n) (a : Step n) : Step n :=
  ⟨a.code.rename f,a.needs.map (Need.rename f),a.frame.map (Frame.rename f)⟩

def Step.pure (ty : Ty n) : Step n := ⟨.pure ty,[],none⟩

def Step.combine (constructor : Ty n → Ty n → Ty n) (x y : Step n) : Step n :=
  ⟨⟨constructor x.code.ty y.code.ty,join x.code.row y.code.row⟩,x.needs ++ y.needs,none⟩

def Step.purify (x : Step n) : Step n := {x with code := .pure x.code.ty}

structure Bounds (n : Nat) where
  up : List (Ty n) := []
  pureArg : Bool := false
  pass : List (Need n) := []
  deriving Repr

def collect (k : Name n) (p : Bounds n) (need : Need n) : Option (Bounds n) :=
  if need.trivial then some p else
  if !need.names.contains k then some {p with pass := p.pass ++ [need]} else
  match need with
  | .val (.var here) upper =>
    if here = k ∧ !(typeSlots upper).contains k then some {p with up := p.up ++ [upper]} else none
  | .eff (.var here) .empty =>
    if here = k then some {p with pureArg := true} else none
  | _ => none

def makeLambda (k : Name n) (body : Step n) : Option (Step n) := do
  let found ← body.needs.foldlM (collect k) {}
  let x : Code n :=
    ⟨found.up.foldl meet (.var k),if found.pureArg then .empty else .var k⟩
  let y := body.code.subst (select k x)
  return ⟨.pure (.arrow x.ty x.row y.ty y.row),found.pass,
    some ⟨k,found.up,found.pureArg,body.code⟩⟩

def applyFrame (o : Frame n) (f x : Step n) : Option (Step n) := do
  let owns := fun k => decide (k = o.argName)
  if Parametric.valuesPositive owns .pos o.body.ty && !f.needs.any (fun g => g.names.contains o.argName) then
    let fits := o.valBounds.map (Need.val x.code.ty)
    let row := if o.pureArg then [Need.eff x.code.row .empty] else []
    let actual := o.body.subst (select o.argName x.code)
    return ⟨⟨actual.ty,join f.code.row actual.row⟩,f.needs ++ x.needs ++ fits ++ row,none⟩
  else none

def apply (f x : Step n) : Option (Step n) :=
  match f.frame with
  | some closure => applyFrame closure f x
  | none =>
    match f.code.ty with
    | .arrow domain req result row =>
      some ⟨⟨result,join f.code.row row⟩,
        f.needs ++ x.needs ++ [.val x.code.ty domain,.eff x.code.row req],none⟩
    | _ => none

inductive Saved (n : Nat) where
  | mono (value : Code n)
  | poly (code : Step n) (first last : Nat)

def move (first last next : Nat) : Name n → Name n
  | .parameter (.localSlot i) =>
    if first ≤ i && i < last then localName (next + (i - first)) else localName i
  | other => other

def use (saved : Saved n) (next : Nat) : Step n × Nat :=
  match saved with
  | .mono c => (⟨c,[],none⟩,next)
  | .poly c first last => ((c.rename (move first last next)).purify,next + (last - first))

end Yulang.I145.C697.Emitter
