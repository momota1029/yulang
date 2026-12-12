import Fresh.EffectStateHandler

/-! Interpret the two recursive calls directly. On a miss each external
    resumption starts with the state at the point of suspension. -/
namespace Fresh.Effect
variable {n : Nat} {α : Type}

def Cell.remaining (s : Cell) (rows : Groups n) (z : Place n) :=
  (rows.subtract z s.write .total).subtract z s.read .total

namespace StateHandler

def dispatch (h : StateHandler) (z : Place n) (o : Mark n) (old x u : Nat) :=
  if o = origin z.zone h.first.key then some (h.first.step old x u)
  else if o = origin z.zone h.second.key then some (h.second.step old x u)
  else none

/-- u encodes the unit response. The value arm returns both the
    result of the action and the final state. -/
def run (h : StateHandler) (z : Place n) (u : Nat) : Trace n α → Nat → Trace n (α × Nat)
  | .ret a, old => .ret (a,old)
  | .ask o x k, old =>
    match h.dispatch z o old x u with
    | some (next,reply) => h.run z u (k reply) next
    | none => .ask o x fun y => h.run z u (k y) old

variable {h : StateHandler} {s : Cell}

private theorem separate (s : Cell) (z : Place n) :
    origin z.zone s.write ≠ origin z.zone s.read :=
  fun e => s.distinct (congrArg (fun m => m.key.op) e)

theorem dispatch_exact (ok : h.infer = some s) (z : Place n) (o old x u) :
    h.dispatch z o old x u =
      if o = origin z.zone s.write then some (x,u)
      else if o = origin z.zone s.read then some (old,old) else none := by
  rcases (infer_exact _ _).mp ok with ⟨_,w,r,a,b⟩ | ⟨_,w,r,a,b⟩
  · rw [dispatch,w,r,a,b]
  · rw [dispatch,w,r,a,b]
    by_cases e : o = origin z.zone s.write
    · simp only [e,separate,ite_false,ite_true]
    · simp only [e,ite_false]

theorem write (ok : h.infer = some s) (z : Place n) (u old x) (k : Nat → Trace n α) :
    h.run z u (.ask (origin z.zone s.write) x k) old = h.run z u (k u) x := by
  simp only [run,dispatch_exact ok,ite_true]

theorem read (ok : h.infer = some s) (z : Place n) (u old x) (k : Nat → Trace n α) :
    h.run z u (.ask (origin z.zone s.read) x k) old = h.run z u (k old) old := by
  simp only [run,dispatch_exact ok,Ne.symm (separate s z),ite_false,ite_true]

theorem pass (ok : h.infer = some s) (z : Place n) (u old o x) (k : Nat → Trace n α)
    (w : o ≠ origin z.zone s.write) (r : o ≠ origin z.zone s.read) :
    h.run z u (.ask o x k) old = .ask o x (fun y => h.run z u (k y) old) := by
  simp only [run,dispatch_exact ok,w,r,ite_false]

theorem overwrite (ok : h.infer = some s) (z : Place n) (u old x y) (k : Nat → Trace n α) :
    h.run z u (.ask (origin z.zone s.write) x fun _ =>
      .ask (origin z.zone s.write) y fun _ => .ask (origin z.zone s.read) u k) old =
      h.run z u (k y) y := by
  rw [write ok,write ok,read ok]

theorem residual (ok : h.infer = some s) (z : Place n) (u old)
    {t : Trace n α} {rows : Groups n} {P : α → Prop} (fit : t.Fits rows.Has P) :
    (h.run z u t old).Fits (s.remaining rows z).Has (fun a => P a.1) := by
  induction t generalizing old with
  | ret => exact fit
  | ask o x k ih =>
    by_cases w : o = origin z.zone s.write
    · subst o; rw [write ok]; exact ih _ _ (fit.2 _)
    by_cases r : o = origin z.zone s.read
    · subst o; rw [read ok]; exact ih _ _ (fit.2 _)
    rw [pass ok _ _ _ _ _ _ w r]
    refine ⟨?_,fun y => ih y _ (fit.2 y)⟩
    rw [Cell.remaining,Groups.subtract_exact,Fresh.Effect.residual,Groups.subtract_exact]
    exact ⟨⟨fit.1,.inl w⟩,.inl r⟩

/-- A second handler for the same keys at the same position can
    only observe uncaught requests. Its own state stays unchanged. -/
theorem outside {outer : StateHandler} (ok : outer.infer = some s)
    (z : Place n) (u initial) {rows : Groups n} {t : Trace n α} {P : α → Prop}
    (fit : t.Fits (s.remaining rows z).Has P) :
    outer.run z u t initial = t.bind (fun a => .ret (a,initial)) := by
  induction t with
  | ret => rfl
  | ask o x k ih =>
    have miss := fit.1
    rw [Cell.remaining,Groups.subtract_exact,Fresh.Effect.residual,Groups.subtract_exact,
      Fresh.Effect.residual] at miss
    rw [pass ok _ _ _ _ _ _ (miss.1.2.resolve_right (by decide))
      (miss.2.resolve_right (by decide)),Trace.bind]
    exact congrArg (Trace.ask o x) (funext fun y => ih _ (fit.2 y))

end StateHandler
end Fresh.Effect
