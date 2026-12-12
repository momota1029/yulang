import Fresh.EffectEchoRank
import Fresh.EffectClient

/-! A recursive loop reinstalls the same shallow handler around k.
    Runtime matching ignores both the payload type and the answer type. -/
namespace Fresh.Effect.Echo
variable {n : Nat} {α β : Type}

def forward (target : Mark n) : Trace n α → Trace n α
  | .ret x => .ret x
  | .ask o i k =>
    if o = target then forward target (k i)
    else .ask o i fun y => forward target (k y)

def relay : Option (Mark n) → Trace n α → Trace n α
  | none, t => t
  | some e, t => forward e t

theorem done (target : Option (Mark n)) (x : α) :
    relay target (.ret x) = .ret x := by cases target <;> rfl

theorem hit {o : Mark n} {target} (eq : some o = target) (x) (k : Nat → Trace n α) :
    relay target (.ask o x k) = relay target (k x) := by
  subst target
  simp only [relay,forward,ite_true]

theorem miss {o : Mark n} {target} (ne : some o ≠ target) (x) (k : Nat → Trace n α) :
    relay target (.ask o x k) = .ask o x fun i => relay target (k i) := by
  cases target with
  | none => rfl
  | some e => simp only [relay,forward,show o ≠ e from fun m => ne (congrArg some m),ite_false]

theorem seq (target : Option (Mark n)) (t : Trace n α) (f : α → Trace n β) :
    relay target (t.bind f) = (relay target t).bind (fun i => relay target (f i)) := by
  induction t with
  | ret x => rw [Trace.bind,done,Trace.bind]
  | ask o i k ih =>
    by_cases eq : some o = target
    · rw [Trace.bind,hit eq,hit eq,ih]
    · simp only [Trace.bind,miss eq,ih]

/-- A rejected exit would return a raw token. Keeping that case in the
    interpreter makes the success theorem about the original body. -/
def Arm.run (a : Arm) (encode : Base → Nat) (inject : Nat → α) (target : Mark n) :
    Trace n α → Trace n α
  | .ret x => .ret x
  | .ask o i k =>
    if o = target then
      match a with
      | .resume p => a.run encode inject target (k (p.eval i encode Fin.elim0))
      | .exit p => .ret (inject (p.eval i encode Fin.elim0))
    else .ask o i fun y => a.run encode inject target (k y)

theorem Arm.run_exact {a : Arm} (ok : a.check = true) (encode : Base → Nat) (inject : Nat → α)
    (target : Mark n) (t : Trace n α) :
    a.run encode inject target t = forward target t := by
  cases a with
  | exit e => contradiction
  | resume e =>
    have h : e.origin = none := Option.isNone_iff_eq_none.mp ok
    induction t with
    | ret => rfl
    | ask o i k ih =>
      have eq : e.eval i encode Fin.elim0 = i := by rw [Pick.selection,h]; rfl
      simp only [run,forward,eq,ih]

theorem absent (target : Mark n) (t : Trace n α) :
    (forward target t).Fits (fun o => o ≠ target) (fun _ => True) := by
  induction t with
  | ret => trivial
  | ask o i k ih =>
    rw [forward]
    split
    · exact ih _
    · exact ⟨by assumption,ih⟩

end Fresh.Effect.Echo
