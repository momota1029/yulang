import Fresh.EffectOrigin

/-! Requests retain the continuation for every response. A matching arm
    receives the unwrapped continuation. On a miss the handler is kept
    around resumption, including when only the payload pattern failed. -/
namespace Fresh.Effect

inductive Trace (n : Nat) (α : Type) where
  | ret (x : α)
  | ask (event : Mark n) (payload : Nat) (resume : Nat → Trace n α)

abbrev Row (n : Nat) := Mark n → Prop

def join (a b : Row n) : Row n := fun o => a o ∨ b o

namespace Trace
variable {n : Nat} {α β γ : Type}

def bind : Trace n α → (α → Trace n β) → Trace n β
  | .ret a, f => f a
  | .ask o x k, f => .ask o x (fun v => (k v).bind f)

def map (p q : Zone n) (f : α → β) : Trace n α → Trace n β
  | .ret a => .ret (f a)
  | .ask o x k => .ask (move p q o) x fun v => (k v).map p q f

def handle (target : Mark n) (test : Nat → Bool) (value : α → Trace n β)
    (arm : Nat → (Nat → Trace n α) → Trace n β) : Trace n α → Trace n β
  | .ret a => value a
  | .ask o x k =>
    if o = target ∧ test x = true then arm x k
    else .ask o x fun v => (k v).handle target test value arm

def Fits (row : Row n) (result : α → Prop) : Trace n α → Prop
  | .ret a => result a
  | .ask o _ k => row o ∧ ∀ v, (k v).Fits row result

theorem bind_ret (t : Trace n α) : t.bind .ret = t := by
  induction t with
  | ret => rfl
  | ask _ _ _ ih => simp only [bind,ih]

theorem assoc (t : Trace n α) (f : α → Trace n β) (g : β → Trace n γ) :
    (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t with
  | ret => rfl
  | ask _ _ _ ih => simp only [bind,ih]

theorem map_bind (p q : Zone n) (f : α → α) (g : β → β) (t : Trace n α)
    (u v : α → Trace n β) (ok : ∀ a, (u a).map p q g = v (f a)) :
    (t.bind u).map p q g = (t.map p q f).bind v := by
  induction t with
  | ret a => exact ok a
  | ask _ _ _ ih => simp only [map,bind,ih]

theorem map_id (p : Zone n) (t : Trace n α) : t.map p p id = t := by
  induction t with
  | ret => rfl
  | ask _ _ _ ih => simp only [map,move_self,ih]

theorem map_comp (p q r : Zone n) (f : α → β) (g : β → γ) (t : Trace n α) :
    (t.map p q f).map q r g = t.map p r (g ∘ f) := by
  induction t with
  | ret => rfl
  | ask _ _ _ ih => simp only [map,move_comp,ih]

theorem map_handle {a b : Mark n} (p : Zone n) (key : move root p a = b)
    (test : Nat → Bool) (f : α → α) (g : β → β)
    (ret ret' : α → Trace n β)
    (arm arm' : Nat → (Nat → Trace n α) → Trace n β)
    (v : ∀ x, (ret x).map root p g = ret' (f x))
    (h : ∀ x k, (arm x k).map root p g = arm' x (fun i => (k i).map root p f))
    (t : Trace n α) :
    (t.handle a test ret arm).map root p g = (t.map root p f).handle b test ret' arm' := by
  induction t with
  | ret x => exact v x
  | ask o x k ih =>
    have eq : move root p o = b ↔ o = a := by
      rw [← key]; exact ⟨move_injective _ _,congrArg _⟩
    simp only [handle,map,eq]
    split
    · exact h x k
    · simp only [map,ih]

theorem Fits.mono {s t : Row n} {P Q : α → Prop} {x : Trace n α} (h : x.Fits s P)
    (inc : ∀ o, s o → t o) (sub : ∀ a, P a → Q a) : x.Fits t Q := by
  induction x with
  | ret a => exact sub a h
  | ask o _ _ ih => exact ⟨inc o h.1,fun v => ih v (h.2 v)⟩

theorem Fits.bind {a b : Row n} {P : α → Prop} {Q : β → Prop}
    {x : Trace n α} {f : α → Trace n β} (h : x.Fits a P)
    (valid : ∀ u, P u → (f u).Fits b Q) : (x.bind f).Fits (join b a) Q := by
  induction x with
  | ret u => exact (valid _ h).mono (fun _ e => .inl e) (fun _ => id)
  | ask o _ _ ih => exact ⟨.inr h.1,fun v => ih v (h.2 v)⟩

end Trace
end Fresh.Effect
