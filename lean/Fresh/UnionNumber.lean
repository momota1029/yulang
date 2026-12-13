import Fresh.UnionAction
import Fresh.Number

namespace Fresh.Interval.UnionFlow
open Fresh.Number (Arithmetic)

/-- An annotation supplies its named result representations. It admits
    all their subtypes and converts the numeric part at the boundary. -/
def admitted (ks : List Base) : Ty Base := fun a => ks.any (Base.below a)

structure Cast where
  real : Bool
  exactRat : Bool
  deriving Repr, DecidableEq

def castTo (ks : List Base) : Cast := ⟨decide (.float ∈ ks),decide (.rat ∈ ks)⟩

def Cast.tag (c : Cast) : Base → Base
  | .int => if c.real then .float else if c.exactRat then .rat else .int
  | .rat => if c.real then .float else .rat
  | a => a

def Cast.run (c : Cast) : Value → Value
  | .num i => if c.real then .float (Number.toFloat (Rat.ofInt i))
    else if c.exactRat then .rat (Rat.ofInt i) else .num i
  | .rat r => if c.real then .float (Number.toFloat r) else .rat r
  | v => v

@[simp] theorem Cast.kind (c : Cast) (v : Value) : (c.run v).kind = c.tag v.kind := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> cases v <;> rfl

theorem cast_exact (ks : List Base) (a : Base) :
    admitted ks a ↔ (castTo ks).tag a ∈ ks := by
  simp only [admitted,List.any_eq_true]
  constructor
  · rintro ⟨b,m,h⟩
    cases a <;> cases b <;> first | contradiction | exact m | skip
    all_goals simp only [Cast.tag,castTo,decide_eq_true_eq]; split <;> first | assumption | split <;> assumption
  · intro h
    refine ⟨_,h,?_⟩
    cases a <;> simp only [Cast.tag] <;> first | rfl | split <;> first | rfl | split <;> rfl

def ratResult : Option Rat → Outcome
  | some x => .ok (.rat x)
  | none => .abort "division by zero"

def ratOp (op : Arithmetic) (a b : Rat) : Outcome :=
  match op with
  | .eq => .ok (.bit (decide (a = b)))
  | .less => .ok (.bit (decide (a < b)))
  | .greater => .ok (.bit (decide (b < a)))
  | _ => ratResult (Number.ratOp op a b)

def floatOp (op : Arithmetic) (a b : Yulang.Binary64.Value) : Outcome :=
  match op with
  | .add => .ok (.float (Number.add a b))
  | .sub => .ok (.float (Number.add a (Number.negate b)))
  | .mul => .ok (.float (Number.mul a b))
  | .div => .ok (.float (Number.div a b))
  | .eq => .ok (.bit (Yulang.Binary64.eqCheck a b))
  | .less => .ok (.bit (Number.less a b))
  | .greater => .ok (.bit (Number.less b a))

theorem rat_safe {t : Ty Base} (v) (h : t .rat) : (ratResult v).Safe t := by
  cases v with
  | some => exact h
  | none => trivial

end Fresh.Interval.UnionFlow
