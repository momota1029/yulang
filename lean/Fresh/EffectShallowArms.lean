import Fresh.EffectShallowStack

/-! Handlers for open higher-order tails. The outer stack surrounds
    the whole arm, including any computations between resumptions. -/
namespace Fresh.Effect.Shallow
open Twice (Fn power)
open Route (Event cover)
variable {n h : Nat} {α : Type}
variable {l : Row n} {r s : Effects n h} {P : α → Prop}

def abort (x : α) : Handler n h α := fun _ _ => .ret x

def drop (r : Effects n h) (target : Mark h) : Effects n h :=
  {r with higher := fun o => o ≠ target ∧ r.higher o}

theorem abort_checked (l : Row n) (r : Effects n h) (target : Mark h) {x : α} (ok : P x) :
    Checked l P r (drop r target) ⟨target,.shallow,abort x⟩ :=
  ⟨fun _ => id,fun _ ne mem => ⟨ne,mem⟩,fun _ _ _ _ _ => ok⟩

def once (m : Nat) : Handler n h α := fun f k => k (power f m)

def many : List Nat → Nat → Handler n h α
  | [], last => once last
  | m :: ms, last => fun f k => seq (k (power f m)) fun _ => many ms last f k

theorem many_ok (l : Row n) (P : α → Prop) (r : Effects n h) (ms last) :
    Accepts l P r r (many ms last) := by
  induction ms with
  | nil => exact fun _ _ fn _ k => k _ (Twice.power_safe fn last)
  | cons m _ ih =>
    intro T f fn k ok
    exact (ok _ (Twice.power_safe fn m)).seq fun _ _ => ih T f fn k ok

theorem many_checked (l : Row n) (P : α → Prop) (r : Effects n h) (o : Mark h) (ms last) :
    Checked l P r r ⟨o,.shallow,many ms last⟩ :=
  ⟨fun _ => id,fun _ _ => id,many_ok l P r ms last⟩

theorem many_reinstall (l : Row n) (P : α → Prop) (r : Effects n h) (o : Mark h) (ms last) :
    Checked l P r (drop r o) ⟨o,.reinstall,many ms last⟩ :=
  ⟨fun _ => id,fun _ ne mem => ⟨ne,mem⟩,many_ok l P (drop r o) ms last⟩

theorem once_original (o : Mark h) (m) (x : Event n h α) :
    cover applyArm ⟨o,.shallow,once m⟩ x = Twice.Events.handle o m x := by
  induction x <;> simp_all only [cover,Twice.Events.handle,applyArm,id,once]

def redirect (to : Mark h) : Handler n h α := fun f k => .invoke to f k

theorem redirect_checked (l : Row n) (P : α → Prop) (r : Effects n h) (o to : Mark h)
    (allowed : r.higher to) : Checked l P r r ⟨o,.shallow,redirect to⟩ :=
  ⟨fun _ => id,fun _ _ => id,fun T _ fn _ k => ⟨allowed,T,fn,k⟩⟩

/-- The inner frame may resume any positive number of times. The
    outer frame reinstalls itself on each of its own resumptions. -/
theorem all_handled {o : Mark h} {x : Event n h α} (ok : Fits l r P x)
    (only : ∀ k, r.higher k → k = o) (ms a b) (escape : Escape n h α) :
    let out := Route.run applyArm [⟨o,.shallow,many ms a⟩,⟨o,.reinstall,once b⟩] x
    out = Twice.Events.lift (project escape out) ∧ (project escape out).Fits r.ordinary P := by
  have stack : Checks l P r [⟨o,.shallow,many ms a⟩,⟨o,.reinstall,once b⟩] (drop r o) :=
    .cons (many_checked l P r o ms a) (.cons (many_reinstall l P r o [] b) .nil)
  exact (stack.safe ok).closed (fun k mem => mem.1 (only k mem.2)) escape

theorem rethrow (o : Mark h) (f : Fn n) (k : Fn n → Event n h α)
    (outer : Route.Stack h (Handler n h α)) :
    Route.run applyArm (⟨o,.shallow,redirect o⟩ :: outer) (.invoke o f k) =
      Route.run applyArm outer (.invoke o f k) := by
  simp only [Route.run,cover,ite_true,applyArm,id,redirect]

def notify (o : Mark n) (x : Nat) (a : Handler n h α) : Handler n h α :=
  fun f k => .ask o x fun _ => a f k

theorem notify_ok {o : Mark n} {arm : Handler n h α} (x : Nat)
    (allowed : s.ordinary o) (ok : Accepts l P r s arm) :
    Accepts l P r s (notify o x arm) :=
  fun T f fn k next => ⟨allowed,fun _ => ok T f fn k next⟩

/-- Both calls of k raise the same operation. The outer shallow arm
    consumes the first occurrence. The second remains observable. -/
theorem second_escapes (o : Mark h) (f : Fn n) (a b m : Nat) (endK : Fn n → α) :
    Route.run applyArm [⟨o,.shallow,many [a] b⟩,⟨o,.shallow,once m⟩]
      (.invoke o f (fun g => .invoke o g fun u => .ret (endK u))) =
        .invoke o (power f b) (fun u => .ret (endK u)) := by
  simp only [Route.run,cover,applyArm,id,ite_true,many,once,seq]

end Fresh.Effect.Shallow
