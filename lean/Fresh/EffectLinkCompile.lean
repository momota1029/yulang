import Fresh.EffectLinkRoutes
import Fresh.EffectLinkExecution

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

variable {k : Nat} {fs : Functions}

def argument (s : Poly.Locals k) (arg : Term) (sig : Signature) : Build k Unit :=
  Build.bind (arg.generate (Poly.ctx s)) fun t => Build.emit t sig.arg.ref

theorem argument_exact (le : Order k) (s arg sig u) :
    Build.Yields le (argument s arg sig) u ↔
      ∃ t, arg.Types le (Poly.ctx s) t ∧ le t sig.arg.ref := by
  simp only [argument,Build.bind_iff,Term.exact,Build.emit_iff]

namespace Uses

def compile (Γ : Context k) (tag : Ref k) (s : Poly.Locals k) :
    (b : Uses fs) → Slots k b.count → Route → Poly.Code k
  | .result i, _, _ =>
    match s i with
    | none => .fail
    | some g => .ready (Poly.seed (fun _ => .var) g.slot.ty [],g.slot.left)
  | .letVal x rhs b, a, r =>
    Poly.before (rhs.generate (Poly.ctx s)) fun t => b.compile Γ tag (save s x (Poly.plain t)) a r
  | .apply x fn arg b, a, r =>
    Poly.before (Poly.step s fn arg) fun entry => b.compile Γ tag (save s x entry) a r
  | .call x i args b, a, r =>
    let f := (fs.get i).erase
    Poly.join (f.compile Γ (Poly.ctx s) (first a) tag args) fun l =>
      b.compile Γ tag (save s x (f.entry args l)) (last a) r
  | .invoke _ _ _ _, _, [] => .fail
  | .invoke x _ arg b, a, (_,sig) :: r =>
    Poly.before (argument s arg sig) fun _ =>
      b.compile Γ tag (save s x (Poly.plain sig.out.ref)) a r

theorem owns (Γ : Context k) (tag s) (b : Uses fs) (a : Slots k b.count) (r) :
    Poly.Owns a (b.compile Γ tag s a r) := by
  induction b generalizing s r with
  | result i =>
    intro q n h
    rw [compile] at h
    split at h
    · contradiction
    · cases h; exact fun _ bad => False.elim (bad rfl)
  | letVal _ _ _ ih | apply _ _ _ _ ih =>
    rw [compile]
    exact Poly.before_owns _ _ _ fun _ => ih _ _ _
  | call x i args b ih =>
    rw [compile]
    exact Poly.join_owns (n := (fs.get i).erase.count) (j := b.count) a _ _
      (fun _ h => (fs.get i).erase.owned _ _ _ _ _ h) fun _ => ih _ _ _
  | invoke x i arg b ih =>
    cases r with
    | nil => exact fun _ _ h => by contradiction
    | cons => rw [compile]; exact Poly.before_owns _ _ _ fun _ => ih _ _ _

end Uses

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
