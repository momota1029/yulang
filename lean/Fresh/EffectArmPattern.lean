import Fresh.EffectShallowCompose

/-! A closed fragment for ordered case and catch. A point describes
    one distinguishable part of a type. Matching can inspect a Boolean
    or a tag. The integer carried by a value is opaque to patterns. -/
namespace Fresh.Effect.Branch

inductive Data (α : Type) where
  | int (i : α)
  | bit (b : Bool)
  | tag (name : String) (payload : Data α)
  deriving DecidableEq, Repr

abbrev Value := Data Nat
abbrev Point := Data Unit
abbrev Domain := List Point

def point : Value → Point
  | .int _ => .int ()
  | .bit b => .bit b
  | .tag t x => .tag t (point x)

def inhabit : Point → Value
  | .int _ => .int 0
  | .bit b => .bit b
  | .tag t x => .tag t (inhabit x)

theorem realized (x) : point (inhabit x) = x := by
  induction x <;> simp_all only [inhabit,point]

def booleans : Domain := [.bit true,.bit false]

theorem bit_mem (b) : Data.bit b ∈ booleans := by cases b <;> simp [booleans]

def widen : Value → Domain
  | .int _ => [.int ()]
  | .bit _ => booleans
  | .tag t v => (widen v).map (.tag t)

theorem widened (v) : point v ∈ widen v := by
  induction v with
  | int => exact .head _
  | bit b => exact bit_mem b
  | tag _ _ ih => exact List.mem_map.mpr ⟨_,ih,rfl⟩

/-- A pattern binds one value. A nested tag binds the selected
    payload, and an or-pattern commits to its first successful side. -/
inductive Pat where
  | bind
  | bit (b : Bool)
  | tag (name : String) (p : Pat)
  | either (left right : Pat)
  deriving Repr

namespace Pat
variable {α : Type}

def pick : Pat → Data α → Option (Data α)
  | .bind, v => some v
  | .bit b, .bit c => if b = c then some (.bit c) else none
  | .tag t p, .tag u v => if t = u then p.pick v else none
  | .either l r, v => (l.pick v).or (r.pick v)
  | _, _ => none

theorem pick_point (p : Pat) (x : Value) :
    (p.pick x).map point = p.pick (point x) := by
  induction p generalizing x with
  | bind => rfl
  | bit b => cases x <;> simp [pick,point]
  | tag t p ih =>
    cases x with
    | tag u x => by_cases e : t = u <;> simp [pick,point,e,ih]
    | _ => rfl
  | either l r a b =>
    rw [pick,pick,← a,← b]
    cases l.pick x <;> rfl

def bindings (p : Pat) (d : Domain) := d.filterMap p.pick

theorem binding {p : Pat} {d : Domain} {x y}
    (m : point x ∈ d) (yes : p.pick x = some y) : point y ∈ p.bindings d :=
  List.mem_filterMap.mpr ⟨_,m,by rw [← pick_point,yes]; rfl⟩

end Pat
end Fresh.Effect.Branch
