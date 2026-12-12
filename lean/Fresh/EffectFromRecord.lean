import Fresh.EffectFromTerm

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

/-- Concatenation models a record literal with interleaved fields and
    spreads. A conditional chooses an entire row, not each key separately. -/
inductive Record where
  | empty
  | field (label : Nat) (value : Term)
  | merge (first rest : Record)
  | branch (condition : Term) (yes no : Record)
  | var (name : Nat)
  | bind (name : Nat) (value body : Record)
  deriving Repr

abbrev Records (k : Nat) := Row (Shape (Ref k))

namespace Record
open Build
variable {k : Nat}

def generate (Γ : Context k) (Δ : Records k) : Record → Build k (Shape (Ref k))
  | .empty => Build.pure (.fixed Args.empty)
  | .field x t => Build.bind (t.generate Γ) fun a => Build.pure (.fixed (single x a))
  | .merge l r =>
    Build.bind (l.generate Γ Δ) fun a =>
    Build.bind (r.generate Γ Δ) fun b => Build.pure (.merge a b)
  | .branch c l r =>
    Build.bind (c.generate Γ) fun g =>
    Build.bind (emit g bool) fun _ =>
    Build.bind (l.generate Γ Δ) fun a =>
    Build.bind (r.generate Γ Δ) fun b => Build.pure (.alt a b)
  | .var x => read (Δ x)
  | .bind x a b => Build.bind (a.generate Γ Δ) fun v => b.generate Γ (overlay (single x v) Δ)

def Types (le : Order k) (Γ : Context k) (Δ : Records k) : Record → Shape (Ref k) → Prop
  | .empty, d => d = .fixed Args.empty
  | .field x t, d => ∃ a, t.Types le Γ a ∧ d = .fixed (single x a)
  | .merge l r, d => ∃ a, l.Types le Γ Δ a ∧ ∃ b, r.Types le Γ Δ b ∧ d = .merge a b
  | .branch c l r, d => ∃ g, c.Types le Γ g ∧ le g bool ∧
      ∃ a, l.Types le Γ Δ a ∧ ∃ b, r.Types le Γ Δ b ∧ d = .alt a b
  | .var x, d => Δ x = some d
  | .bind x a b, d => ∃ v, a.Types le Γ Δ v ∧ b.Types le Γ (overlay (single x v) Δ) d

theorem exact (r : Record) (le : Order k) (Γ Δ d) :
    Yields le (r.generate Γ Δ) d ↔ r.Types le Γ Δ d := by
  induction r generalizing Δ d with
  | merge _ _ il ir | branch _ _ _ il ir =>
    simp [generate,Types,bind_iff,pure_iff,Term.exact,emit_iff,il,ir]
  | bind _ _ _ ia ib => simp only [generate,Types,bind_iff,ia,ib]
  | field => simp only [generate,Types,bind_iff,pure_iff,Term.exact]
  | empty => exact pure_iff ..
  | var => exact read_iff ..

end Record
end Fresh.Effect.Branch.Regular.Nested.Args.Source
