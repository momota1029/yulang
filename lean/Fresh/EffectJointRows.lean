import Fresh.EffectJointShape
import Fresh.EffectDefaultCapture

/-! A lambda may perform operations while matching its first argument.
    Its declaration by itself performs none. Only direct invocations of
    that lambda make a fresh instance and match the pattern. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults
variable {k : Nat}

structure Function where
  params : List Defaults.Field
  positional : List Nat
  body : Term

def Function.erase (f : Function) : Poly.Lambda :=
  ⟨f.params.map Defaults.Field.erase,f.positional,f.body⟩

structure Block where
  fn : Function
  body : Poly.Uses
  captured : Store := empty

def Block.erase (e : Block) : Poly.Block := ⟨e.fn.erase,e.body,e.captured⟩

def events (f : Function) : Poly.Uses → List Op
  | .result _ => []
  | .letVal _ _ b | .apply _ _ _ b => events f b
  | .call _ args b => effectsFor (shape args) f.params ++ events f b

/-- An operation is required if one invocation admits an input
    missing a field whose default requests that operation. -/
def Needs (f : Function) (op : Op) : Poly.Uses → Prop
  | .result _ => False
  | .letVal _ _ b | .apply _ _ _ b => Needs f op b
  | .call _ args b => Needed (shape args) f.params op ∨ Needs f op b

theorem events_exact (f : Function) (b : Poly.Uses) (op : Op) :
    op ∈ events f b ↔ Needs f op b := by
  induction b with
  | result => simp [events,Needs]
  | letVal _ _ _ ih | apply _ _ _ _ ih => exact ih
  | call _ _ _ ih => simp only [events,Needs,List.mem_append,effects_exact,ih]

theorem same_effects {d : Form} {t : Shape (Ref k)} (h : Same d t)
    (ps : List Defaults.Field) (op : Op) :
    op ∈ effectsFor t ps ↔ op ∈ effectsFor d ps := by
  unfold Same at h
  simp only [effects_exact,Needed,← Shape.exact,h]

namespace Block
variable (e : Block)

def operations := events e.fn e.body
def effects := parents e.operations

def Covers (row : List Nat) :=
  ∀ op, Needs e.fn op e.body → op.parent ∈ row

theorem exact (i) : i ∈ e.effects ↔ ∃ op, Needs e.fn op e.body ∧ op.parent = i := by
  simp only [effects,parents,List.mem_eraseDups,List.mem_map,operations,events_exact]

theorem least (row) : e.effects ⊆ row ↔ e.Covers row := by
  constructor
  · intro sub op need
    exact sub ((e.exact _).mpr ⟨op,need,rfl⟩)
  · intro all i hit
    obtain ⟨op,h,rfl⟩ := (e.exact _).mp hit
    exact all op h

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
