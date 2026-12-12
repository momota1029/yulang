import Fresh.EffectPayloadValues

/-! Lift each existing lowering combinator to the two typing
    interpretations, retaining its row transformer and its machine. -/
namespace Fresh.Effect.Payload
open Interval

structure Program (Γ : List Shape) (a : Shape) where
  core : Plan Γ a
  check : ∀ {n}, (d : Rules) → World n → Layout core.sites n → Place n →
    Context d Γ → Result d a
  exactTypes : ∀ {n v ρ} (w : World n) (s : Layout core.sites n) (z : Place n)
    {δ : Context symbolic Γ} {η : Context (ground v ρ) Γ}, Match δ η →
    Agrees (check symbolic w s z δ) (check (ground v ρ) w s z η)
  safe : ∀ {n v ρ} (w : World n) (s : Layout core.sites n) (z : Place n)
    {δ : Context (ground v ρ) Γ} {η : Facts n Γ} {σ : Env n Γ}, Tracks w δ η σ →
    Certified w (check (ground v ρ) w s z δ) (core.infer s z η) (core.lower.reference s z.zone σ)

namespace Program
variable {Γ : List Shape} {a b : Shape}

def var (i : Ref Γ a) : Program Γ a where
  core := .var i
  check _ _ _ _ δ := δ _ i
  exactTypes {_ _ _} _ _ _ {_ _} h := h _ i
  safe {_ _ _} _ _ _ {_ _ _} h := h _ i

def lit (i : Nat) : Program Γ .atom where
  core := .lit i
  check d w _ _ _ := pureT (a := .atom) (d.one (token w.kind w.unit i))
  exactTypes {_ _ _} _ _ _ {_ _} _ := .pure (same_one _ _ _)
  safe {_ v ρ} w _ _ {_ _ _} _ := by
    apply Certified.pure
    change Center.Le v (w.ty i) (Named.eval ρ (token w.kind w.unit i))
    rw [token_eval]
    exact Center.refl _ _

def send (k : Request) (x : Program Γ .atom) : Program Γ .atom where
  core := .send k x.core
  check d w s z δ := seqT (x.check d w s z δ) (request d w z k)
  exactTypes {_ _ _} w s z {_ _} h := by
    have eq := x.exactTypes w s z h
    exact eq.seq (request_exact w z k eq.2)
  safe {_ _ _} w s z {_ _ _} h := (x.safe w s z h).seq fun _ m => request_sound z k m

def bind (x : Program Γ a) (y : Program (a :: Γ) b) : Program Γ b where
  core := .bind x.core y.core
  check d w s z δ := seqT (x.check d w (left s) z δ) fun p =>
    y.check d w (right s) z (δ.put (pureT p))
  exactTypes {_ _ _} w _ z {_ _} h := by
    apply (x.exactTypes w _ z h).seq
    exact y.exactTypes w _ z (h.put (.pure (x.exactTypes w _ z h).2))
  safe {_ _ _} w _ z {_ _ _} h := (x.safe w _ z h).seq fun _ m => y.safe w _ z (h.value m)

def branch (test : Nat → Bool) (x : Program Γ .atom) (yes no : Program Γ a) :
    Program Γ a where
  core := .branch test x.core yes.core no.core
  check d w s z δ := seqT (x.check d w (left s) z δ) fun _ =>
    bothT (yes.check d w (left (right s)) z δ) (no.check d w (right (right s)) z δ)
  exactTypes {_ _ _} w _ z {_ _} h :=
    (x.exactTypes w _ z h).seq ((yes.exactTypes w _ z h).both (no.exactTypes w _ z h))
  safe {_ _ _} w _ z {_ _ _} h := (x.safe w _ z h).seq fun i _ =>
    (yes.safe w _ z h).branch (no.safe w _ z h) (test i)

def pair (x : Program Γ a) (y : Program Γ b) : Program Γ (.pair a b) where
  core := .pair x.core y.core
  check d w s z δ := seqT (x.check d w (left s) z δ) fun p =>
    seqT (y.check d w (right s) z δ) fun q => pureT (a := .pair a b) (p,q)
  exactTypes {_ _ _} w _ z {_ _} h := by
    apply (x.exactTypes w _ z h).seq
    apply (y.exactTypes w _ z h).seq
    exact .pure ⟨(x.exactTypes w _ z h).2,(y.exactTypes w _ z h).2⟩
  safe {_ _ _} w _ z {_ _ _} h := (x.safe w _ z h).seq fun _ l =>
    (y.safe w _ z h).seq fun _ r => .pure ⟨l,r⟩

def fst (x : Program Γ (.pair a b)) : Program Γ a where
  core := .fst x.core
  check d w s z δ := seqT (x.check d w s z δ) fun p => pureT p.1
  exactTypes {_ _ _} w s z {_ _} h := by
    have eq := x.exactTypes w s z h
    exact eq.seq (.pure eq.2.1)
  safe {_ _ _} w s z {_ _ _} h := (x.safe w s z h).seq fun _ m => .pure m.1

def snd (x : Program Γ (.pair a b)) : Program Γ b where
  core := .snd x.core
  check d w s z δ := seqT (x.check d w s z δ) fun p => pureT p.2
  exactTypes {_ _ _} w s z {_ _} h := by
    have eq := x.exactTypes w s z h
    exact eq.seq (.pure eq.2.2)
  safe {_ _ _} w s z {_ _ _} h := (x.safe w s z h).seq fun _ m => .pure m.2

end Program
end Fresh.Effect.Payload
