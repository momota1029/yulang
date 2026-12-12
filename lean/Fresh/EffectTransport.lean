import Fresh.EffectTrace

/-! Signed transport acts on latent computations too. A strict closure
    takes a value. An action consumer takes a suspended computation.
    Transform the input in the opposite direction in both cases. -/
namespace Fresh.Effect

inductive Shape where
  | atom
  | pair (a b : Shape)
  | plain (a b : Shape)
  | handler (a b : Shape)
  deriving DecidableEq, Repr

def Val (n : Nat) : Shape → Type
  | .atom => Nat
  | .pair a b => Val n a × Val n b
  | .plain a b => Val n a → Trace n (Val n b)
  | .handler a b => Trace n (Val n a) → Trace n (Val n b)

abbrev Run (n a) := Trace n (Val n a)

def carry (p q : Zone n) : (s : Shape) → Val n s → Val n s
  | .atom, a => a
  | .pair a b, x => (carry p q a x.1,carry p q b x.2)
  | .plain a b, f => fun x => (f (carry q p a x)).map p q (carry p q b)
  | .handler a b, f => fun t => (f (t.map q p (carry q p a))).map p q (carry p q b)

def cross (p q : Zone n) (s : Shape) (t : Run n s) : Run n s := t.map p q (carry p q s)

variable {n : Nat} (p q r : Zone n)

theorem carry_comp (s x) :
    carry q r s (carry p q s x) = carry p r s x := by
  induction s generalizing p q r with
  | atom => rfl
  | pair a b l h => simp only [carry,l,h]; rfl
  | plain a b l h =>
    funext u
    simp only [carry,l,Trace.map_comp,Function.comp_def,h]
  | handler a b l h =>
    funext t
    simp only [carry,Trace.map_comp,Function.comp_def,l,h]

theorem carry_self (s) : carry p p s = id := by
  induction s with
  | atom => rfl
  | pair a b l h => funext x; simp only [carry,l,h,id_eq]; rfl
  | plain a b l h => funext f x; simp only [carry,l,h,id_eq,Trace.map_id]
  | handler a b l h => funext f x; simp only [carry,l,h,id_eq,Trace.map_id]

theorem cross_comp (s t) : cross q r s (cross p q s t) = cross p r s t := by
  simp only [cross,Trace.map_comp,Function.comp_def,carry_comp]

@[simp] theorem cross_self (s t) : cross p p s t = t := by
  rw [cross,carry_self,Trace.map_id]

@[simp] theorem cross_back (s t) : cross q p s (cross p q s t) = t := by
  rw [cross_comp,cross_self]

@[simp] theorem carry_back (s x) : carry q p s (carry p q s x) = x := by
  rw [carry_comp,carry_self]; rfl

def force {α β : Type} (f : α → Trace n β) (arg : Trace n α) := arg.bind f

/-- Transporting a strict-to-handler cast cancels the reverse wrapper
    on the argument, preserving its original requests and continuations. -/
theorem force_cross (a b) (f : Val n (.plain a b)) :
    carry p q (.handler a b) (force f) = force (carry p q (.plain a b) f) := by
  funext arg
  change cross p q b ((cross q p a arg).bind f) = _
  have step (x) : (f x).map p q (carry p q b) =
      carry p q (.plain a b) f (carry p q a x) := by simp only [carry,carry_back]
  rw [cross,Trace.map_bind _ _ _ _ _ _ _ step]
  change (cross p q a (cross q p a arg)).bind _ = _
  rw [cross_back]; rfl

theorem force_ask (a b) (f : Val n (.plain a b)) (o v k) :
    carry p q (.handler a b) (force f) (.ask o v k) =
      .ask o v (fun i => carry p q (.handler a b) (force f) (k i)) := by
  rw [force_cross]
  rfl

end Fresh.Effect
