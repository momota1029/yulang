import Fresh.EffectLinkSyntax

/-! A source program using only its one let-bound function is unchanged
    when the list of functions has one entry and there are no SCC calls. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval
variable {k : Nat} {S : Type}

def embedUses (f : Joint.Function) : Poly.Uses → Uses [f]
  | .result i => .result i
  | .letVal x rhs b => .letVal x rhs (embedUses f b)
  | .call x args b => .call x 0 args (embedUses f b)
  | .apply x g arg b => .apply x g arg (embedUses f b)

theorem embedUses_ops (f : Joint.Function) (b : Poly.Uses) :
    (embedUses f b).ops = Joint.events f b := by
  induction b with
  | result => rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih => exact ih
  | call _ _ _ ih => rw [embedUses,Uses.ops,Joint.events,ih]; rfl

theorem embedUses_count (f : Joint.Function) (b : Poly.Uses) :
    (embedUses f b).count = b.count f.erase := by
  induction b with
  | result => rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih => exact ih
  | call _ _ _ ih => rw [embedUses,Uses.count,Poly.Uses.count,ih]; rfl

/-- Only the length index changes. The selected slot is identical. -/
def resize {n m : Nat} (h : n = m) (a : Slots k n) : Slots k m :=
  fun i => a (Fin.cast h.symm i)

theorem embedUses_types (f : Joint.Function) (b : Poly.Uses) (p : Scc.Program) (ρ : Named.Env)
    (Γ : Context k) (tag) (m : Graph 0 S) (v row s a z) :
    (embedUses f b).Types p ρ Γ tag m v row s a z ↔
      Joint.Types f Γ tag m v row s b (resize (embedUses_count f b) a) z := by
  induction b generalizing s with
  | result => rfl
  | letVal x rhs b ih =>
    simp only [embedUses,Uses.Types,Uses.Judges,Joint.Types]
    exact exists_congr fun t => and_congr_right fun _ => ih _ _
  | apply x g arg b ih =>
    simp only [embedUses,Uses.Types,Uses.Judges,Joint.Types]
    exact exists_congr fun fn => and_congr_right fun _ =>
      exists_congr fun t => and_congr_right fun _ =>
        exists_congr fun next => and_congr_right fun _ => ih _ _
  | call x args b ih =>
    change (∃ entry, Joint.Invokes f Γ (Poly.ctx s) (first a) tag args m v entry row ∧
        (embedUses f b).Types p ρ Γ tag m v row (save s x entry) (last a) z) ↔
      Joint.Types f Γ tag m v row s (.call x args b)
        (resize (congrArg (f.erase.count + ·) (embedUses_count f b)) a) z
    rw [Joint.Types]
    exact exists_congr fun entry => and_congr_right fun _ => ih _ _

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
