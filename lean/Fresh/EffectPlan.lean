import Fresh.EffectSummary

/-! Lowering and row inference share the same lexical site count.
    No boundary numbers, output rows or cast nodes are inputs. -/
namespace Fresh.Effect
abbrev Facts (n : Nat) (Γ : List Shape) := ∀ a, Ref Γ a → Estimate n a

variable {Γ : List Shape} {n : Nat} {a b c : Shape}

def Facts.put (δ : Facts n Γ) (x : Estimate n a) : Facts n (a :: Γ)
  | _, .here => x
  | _, .next i => δ _ i

def Facts.empty : Facts n [] := fun _ i => nomatch i

def Related (δ : Facts n Γ) (σ : Env n Γ) :=
  ∀ a i, Bounds (δ a i) (σ a i)

theorem Related.put {δ : Facts n Γ} {σ : Env n Γ} (h : Related δ σ)
    {x : Estimate n a} {t : Run n a} (ok : Bounds x t) :
    Related (δ.put x) (σ.put t) := by
  intro _ i
  cases i with
  | here => exact ok
  | next j => exact h _ j

theorem Related.value {δ : Facts n Γ} {σ : Env n Γ} (h : Related δ σ)
    {x : Abstract n a} {u : Val n a} (ok : Models a x u) :
    Related (δ.put (pureVal x)) (σ.put (.ret u)) := h.put ok

structure Plan (Γ : List Shape) (a : Shape) where
  sites : Nat
  lower : Expr Γ a sites
  infer : ∀ {n}, Layout sites n → Place n → Facts n Γ → Estimate n a
  sound : ∀ {n} (s : Layout sites n) (z : Place n)
    {δ : Facts n Γ} {σ : Env n Γ}, Related δ σ →
      Bounds (infer s z δ) (lower.reference s z.zone σ)

namespace Plan

def var (i : Ref Γ a) : Plan Γ a where
  sites := 0
  lower := .var i
  infer _ _ δ := δ _ i
  sound {_} _ _ {_ _} h := h _ i

def lit (x : Nat) : Plan Γ .atom where
  sites := 0
  lower := .lit x
  infer _ _ _ := pureVal (a := .atom) ()
  sound {_} _ _ {_ _} _ := trivial

def send (k : Request) (x : Plan Γ .atom) : Plan Γ .atom where
  sites := x.sites
  lower := .send (k.key) x.lower
  infer s z δ := seqRows (x.infer s z δ) (fun _ => (.one z k,()))
  sound {_} s z {_ _} h := (x.sound s z h).seq fun _ _ =>
    ⟨(Groups.one_exact _ _ _).mpr rfl,fun _ => trivial⟩

def bind (x : Plan Γ a) (y : Plan (a :: Γ) b) : Plan Γ b where
  sites := x.sites + y.sites
  lower := .bind x.lower y.lower
  infer s z δ := seqRows (x.infer (left s) z δ) fun u =>
    y.infer (right s) z (δ.put (pureVal u))
  sound {_} _ z {_ _} h := (x.sound _ z h).seq fun _ m => y.sound _ z (h.value m)

def alternatives (x y : Estimate n a) : Estimate n a :=
  (x.1.merge y.1,combine a x.2 y.2)

theorem branch_bound {x y : Estimate n a} {l r : Run n a}
    (hl : Bounds x l) (hr : Bounds y r) (test : Bool) :
    Bounds (alternatives x y) (if test then l else r) := by
  cases test
  · exact Trace.Fits.mono hr (fun _ m => (Groups.merge_exact _ _ _).mpr (.inr m))
      (fun _ h => Models.combine_ok _ (.inr h))
  · exact Trace.Fits.mono hl (fun _ m => (Groups.merge_exact _ _ _).mpr (.inl m))
      (fun _ h => Models.combine_ok _ (.inl h))

def branch (test : Nat → Bool) (x : Plan Γ .atom) (yes no : Plan Γ a) : Plan Γ a where
  sites := x.sites + (yes.sites + no.sites)
  lower := .branch test x.lower yes.lower no.lower
  infer s z δ := seqRows (x.infer (left s) z δ) fun _ =>
    alternatives (yes.infer (left (right s)) z δ) (no.infer (right (right s)) z δ)
  sound {_} _ z {_ _} h := (x.sound _ z h).seq fun v _ =>
    branch_bound (yes.sound _ z h) (no.sound _ z h) (test v)

def pair (x : Plan Γ a) (y : Plan Γ b) : Plan Γ (.pair a b) where
  sites := x.sites + y.sites
  lower := .pair x.lower y.lower
  infer s z δ := seqRows (x.infer (left s) z δ) fun u =>
    seqRows (y.infer (right s) z δ) fun v => pureVal (a := .pair a b) (u,v)
  sound {_} _ z {_ _} h := (x.sound _ z h).seq fun _ l =>
    (y.sound _ z h).seq fun _ r => ⟨l,r⟩

def fst (x : Plan Γ (.pair a b)) : Plan Γ a where
  sites := x.sites
  lower := .fst x.lower
  infer s z δ := seqRows (x.infer s z δ) fun u => pureVal u.1
  sound {_} s z {_ _} h := (x.sound s z h).seq fun _ m => m.1

def snd (x : Plan Γ (.pair a b)) : Plan Γ b where
  sites := x.sites
  lower := .snd x.lower
  infer s z δ := seqRows (x.infer s z δ) fun u => pureVal u.2
  sound {_} s z {_ _} h := (x.sound s z h).seq fun _ m => m.2

end Plan
end Fresh.Effect
