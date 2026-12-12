import Fresh.EffectEndo

/-! Type analysis is an enrichment of the existing Source lowering.
    Erasing it recovers the prior plan, including all hygiene sites. -/
namespace Fresh.Effect
open Payload
variable {Γ : List Shape} {a b r : Shape}

namespace Payload.Program

def apply? (b : Shape) (f : Program Γ r) (x : Program Γ a) : Option (Program Γ b) :=
  if h : r = .plain a b then some (pipe x (h ▸ f))
  else if h : r = .handler a b then some (call (h ▸ f) x)
  else match a, x with
    | .plain l t, g =>
      if h : r = .plain (.handler l t) b then some (pass (h ▸ f) g)
      else none
    | _, _ => none

theorem apply_core (f : Program Γ r) (x : Program Γ a) (b) :
    (apply? b f x).map Program.core = Source.apply? b f.core x.core := by
  unfold apply? Source.apply?
  split
  · subst r; rfl
  · split
    · subst r; rfl
    · cases a with
      | plain l t =>
        dsimp only
        split
        · subst r; rfl
        · rfl
      | _ => rfl

end Payload.Program

namespace Source

def analyze {Γ a} : Source Γ a → Option (Program Γ a)
  | .var i => some (.var i)
  | .lit x => some (.lit x)
  | .send k x => return .send k (← x.analyze)
  | .endo t f => return .endo t (← f.analyze)
  | .bind x y => return .bind (← x.analyze) (← y.analyze)
  | .branch test x yes no => return .branch test (← x.analyze) (← yes.analyze) (← no.analyze)
  | .pair x y => return .pair (← x.analyze) (← y.analyze)
  | .fst x => return .fst (← x.analyze)
  | .snd x => return .snd (← x.analyze)
  | .fn (a := dom) ann body => do
    let p ← body.analyze
    return .fn (if dom.latent then .region ann.permission p else p)
  | .consumer ann body => return .consumer (.region ann.permission (← body.analyze))
  | .app f x => do Program.apply? _ (← f.analyze) (← x.analyze)
  | .handle k pat x arm => return .handle k pat (← x.analyze) (← arm.analyze)

theorem analyze_core (e : Source Γ a) :
    e.analyze.map Program.core = e.lower := by
  induction e with
  | var | lit => rfl
  | endo _ x ih | send _ x ih | fst x ih | snd x ih | consumer _ x ih =>
    rw [analyze,lower,← ih]
    cases x.analyze <;> rfl
  | @fn a _ _ ann x ih =>
    rw [analyze,lower,← ih]
    cases x.analyze <;> cases a.latent <;> rfl
  | branch _ x yes no hx hy hn =>
    rw [analyze,lower,← hx,← hy,← hn]
    cases x.analyze <;> cases yes.analyze <;> cases no.analyze <;> rfl
  | pair x y hx hy | bind x y hx hy | handle _ _ x y hx hy =>
    rw [analyze,lower,← hx,← hy]
    cases x.analyze <;> cases y.analyze <;> rfl
  | app f x hf hx =>
    rw [analyze,lower,← hf,← hx]
    cases f.analyze <;> cases x.analyze <;> first | rfl | exact Program.apply_core _ _ _

theorem analyze_exact (e : Source Γ a) : e.analyze.isSome = true ↔ e.Well := by
  rw [← lower_exact,← analyze_core,Option.isSome_map]

end Source
end Fresh.Effect
