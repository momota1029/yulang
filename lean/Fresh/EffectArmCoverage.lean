import Fresh.EffectArmPattern

/-! Coverage tracks parts of a payload. The type of a residual
    variant keeps every original payload at any surviving tag. -/
namespace Fresh.Effect.Branch

def tag : Point → Option String
  | .tag name _ => some name
  | _ => none

structure Scope where
  input : Domain
  pending : Domain

namespace Scope

def start (d : Domain) : Scope := ⟨d,d⟩

def visible (s : Scope) :=
  s.input.filter fun x => s.pending.any fun y => decide (tag y = tag x)

theorem visible_exact (s : Scope) (x) :
    x ∈ s.visible ↔ x ∈ s.input ∧ ∃ y ∈ s.pending, tag y = tag x := by
  simp [visible]

theorem whole_tag {s : Scope} {t : String} {u v : Point}
    (m : Data.tag t u ∈ s.pending) (other : Data.tag t v ∈ s.input) :
    Data.tag t v ∈ s.visible :=
  (s.visible_exact _).mpr ⟨other,_,m,rfl⟩

def Live (s : Scope) (x : Value) := point x ∈ s.input ∧ point x ∈ s.pending

theorem Live.member {s : Scope} {x} (ok : s.Live x) : point x ∈ s.visible :=
  (s.visible_exact _).mpr ⟨ok.1,_,ok.2,rfl⟩

def skip (s : Scope) (p : Pat) (guarded : Bool) : Scope :=
  ⟨s.input,s.pending.filter fun x => guarded || (p.pick x).isNone⟩

theorem skip_exact (s : Scope) (p g x) :
    x ∈ (s.skip p g).pending ↔ x ∈ s.pending ∧ (g = true ∨ p.pick x = none) := by
  simp [skip]

theorem Live.skip {s : Scope} {x} (ok : s.Live x) {p : Pat} {g : Bool}
    (miss : g = true ∨ p.pick x = none) : (s.skip p g).Live x :=
  ⟨ok.1,(s.skip_exact ..).mpr ⟨ok.2,miss.imp_right fun h => by rw [← Pat.pick_point,h]; rfl⟩⟩

end Scope
end Fresh.Effect.Branch
