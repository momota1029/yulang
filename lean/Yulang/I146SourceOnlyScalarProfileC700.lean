import Yulang.I146OrdinarySyntaxNamesC700

/-! A source-only syntax profile for the data/Boolean slice of §10.5.1.
It has no type variables, effect rows, witnesses, solver residuals or
display calls. In particular an hidden branch result cannot be used
as a record or pair merely because some assignment makes it so.
This is a proved component, not the final I-146 fragment. -/
namespace Yulang.I146.C700.Profile

open Core.PresenceGeneration (TyTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared.Assembly (Value Port findField literalRecord)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I145.C697.Surface (Existing)

inductive Shape where
  | root
  | literal (value : Inference.Base)
  | hidden
  | empty
  | pair (left right : Shape)
  | record (label : Nat) (field rest : Shape)
  | variant (label : Nat) (value : Shape)
  deriving Repr

structure Sketch where
  shape : Shape
  requiresBool : Bool
  deriving Repr

def Shape.fieldAt (label : Nat) : Shape → Option Shape
  | .record key value tail => if label = key then some value else fieldAt label tail
  | _ => none

def Shape.width : Shape → Bool
  | .empty => true
  | .record _ _ tail => width tail
  | _ => false

def Shape.boolTest : Shape → Option Bool
  | .root => some true
  | .literal .bool => some false
  | _ => none

def layout : List Shape → Resolved s → Option Sketch
  | env,.var i => (env[i]?).map (fun sh => ⟨sh,false⟩)
  | _,.lit b => some ⟨.literal b,false⟩
  | _,.emptyRecord => some ⟨.empty,false⟩
  | env,.pair a b => do
    let l ← layout env a
    let r ← layout env b
    return ⟨.pair l.shape r.shape,l.requiresBool || r.requiresBool⟩
  | env,.fst body => do
    let seen ← layout env body
    let .pair l _ := seen.shape | none
    return ⟨l,seen.requiresBool⟩
  | env,.snd body => do
    let seen ← layout env body
    let .pair _ r := seen.shape | none
    return ⟨r,seen.requiresBool⟩
  | env,.record label x tail => do
    let a ← layout env x
    let b ← layout env tail
    if b.shape.width then return ⟨.record label a.shape b.shape,a.requiresBool || b.requiresBool⟩ else none
  | env,.field label t => do
    let r ← layout env t
    let f ← r.shape.fieldAt label
    return ⟨f,r.requiresBool⟩
  | env,.variant label t => do
    let r ← layout env t
    return ⟨.variant label r.shape,r.requiresBool⟩
  | env,.branch g a b => do
    let h ← layout env g
    let needed ← h.shape.boolTest
    let l ← layout env a
    let r ← layout env b
    return ⟨.hidden,((h.requiresBool || needed) || l.requiresBool) || r.requiresBool⟩
  | env,.letE a b => do
    if a.embed.isValue then none else
      let l ← layout env a
      let r ← layout (l.shape :: env) b
      return ⟨r.shape,l.requiresBool || r.requiresBool⟩
  | _,_ => none
termination_by structural _env t => t

inductive Matches (n : Nat) : Shape → Value n → Prop
  | root : Matches n .root (.var binder)
  | literal (b : Inference.Base) : Matches n (.literal b) (.base b)
  | hidden : Existing t → Matches n .hidden t
  | empty : Matches n .empty .exactEmpty
  | pair : Matches n a x → Matches n b y → Matches n (.pair a b) (.pair x y)
  | record (key : Nat) : Matches n a x → Matches n b y → Matches n (.record key a b) (.record key x y)
  | variant (key : Nat) : Matches n a x → Matches n (.variant key a) (.variant key x)

theorem matches_existing {p : Shape} {x : Value n} (fit : Matches n p x) : Existing x := by
  induction fit with
  | root => exact .var _
  | literal b => exact .base b
  | hidden h => exact h
  | empty => exact .empty
  | pair _ _ a b => exact .pair a b
  | record tag _ _ a b => exact .record tag a b
  | variant tag _ a => exact .variant tag a

theorem width_matches {p : Shape} {x : Value n} (fit : Matches n p x) (wide : p.width = true) :
    literalRecord x = true := by
  induction fit with
  | empty => rfl
  | record key f r ih ihR => exact ihR wide
  | _ => cases wide

theorem test_matches {p : Shape} {x : Value n} (fit : Matches n p x) (b : Bool)
    (seen : p.boolTest = some b) : BoolLedger.test x = some b := by
  cases fit with
  | root => exact seen
  | literal q => cases q <;> first | exact seen | cases seen
  | _ => cases seen

theorem field_matches {p q : Shape} {x : Value n} (fit : Matches n p x) (key : Nat)
    (ran : p.fieldAt key = some q) :
    ∃ field, findField key x = some field ∧ Matches n q field := by
  induction fit with
  | record tag f rest hl hr =>
    by_cases eq : key = tag
    · simp [Shape.fieldAt,eq] at ran
      subst q
      exact ⟨_,by simp [findField,eq],f⟩
    · simp [Shape.fieldAt,eq] at ran
      obtain ⟨val,found,h⟩ := hr ran
      exact ⟨val,by simp [findField,eq,found],h⟩
  | _ => cases ran

end Yulang.I146.C700.Profile
