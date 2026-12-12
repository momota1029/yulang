import Fresh.EffectRouteArm

/-! Operational interpretation of a nested stack. An arm may discard
    the continuation or use it more than once. Reinstallation applies
    to the resumption only. The arm itself runs under the outer frames. -/
namespace Fresh.Effect.Route
open Twice (Fn)
open Twice.Events (lift)
abbrev Event (n h : Nat) (α : Type) := Twice.Events n α h
abbrev Action (n h : Nat) (α β : Type) :=
  β → Fn n → (Fn n → Event n h α) → Event n h α

variable {h n : Nat} {α β : Type} (act : Action n h α β)

def cover (f : Frame h β) : Event n h α → Event n h α
  | .ret x => .ret x
  | .ask o x k => .ask o x fun i => cover f (k i)
  | .invoke o x k =>
    if o = f.target then
      match f.mode with
      | .shallow => act f.arm x k
      | .reinstall => act f.arm x fun g => cover f (k g)
    else .invoke o x fun g => cover f (k g)

def run : Stack h β → Event n h α → Event n h α
  | [], x => x
  | f :: s, x => run s (cover act f x)

theorem append (s t : Stack h β) (x) : run act (s ++ t) x = run act t (run act s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem ret (s : Stack h β) (x) : run act s (.ret x) = .ret x := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem ask (s : Stack h β) (o x k) :
    run act s (.ask o x k) = .ask o x (fun i => run act s (k i)) := by
  induction s generalizing k with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem forward {s : Stack h β} {o} (miss : pick o s = none) (x k) :
    run act s (.invoke o x k) = .invoke o x (fun g => run act s (k g)) := by
  induction s generalizing k with
  | nil => rfl
  | cons f s ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp ((pending ..).mp miss)
    rw [run,cover,ite_eq_right ne,ih ((pending ..).mpr rest)]
    rfl

/-- First match as a decomposition, retaining the frames inside the
    hit so that the same continuation can be used repeatedly. -/
theorem split {o : Mark h} {s : Stack h β} {f t} (hit : First o s f t) :
    ∃ l r, s = l ++ f :: r ∧ pick o l = none ∧ o = f.target ∧ t = l ++ f.resume r := by
  induction hit with
  | @hit f r eq => exact ⟨[],r,rfl,rfl,eq,rfl⟩
  | @skip g _ _ _ ne _ ih =>
    obtain ⟨l,r,rfl,miss,eq,rfl⟩ := ih
    exact ⟨g :: l,r,rfl,by simp [pick,ne,miss],eq,rfl⟩

theorem capture {o : Mark h} {s : Stack h β} {f t} (hit : pick o s = some (f,t)) (x k) :
    ∃ l r, s = l ++ f :: r ∧ t = l ++ f.resume r ∧
      run act s (.invoke o x k) =
        run act r (act f.arm x fun g => run act (l ++ f.resume []) (k g)) := by
  obtain ⟨l,r,rfl,miss,eq,rfl⟩ := split ((pick_exact ..).mp hit)
  refine ⟨l,r,rfl,rfl,?_⟩
  rw [append,forward act miss,run,cover,ite_eq_left eq]
  cases mode : f.mode <;> simp [mode,Frame.resume,append,run]

def repeatAction : Action n h α Nat :=
  fun m f k => k (Twice.power f m)

def execute (s : Stack h Nat) (x : Event n h α) := run repeatAction s x

theorem caught {s : Stack h Nat} {o f t} (hit : pick o s = some (f,t))
    (x : Fn n) (k : Fn n → Event n h α) :
    execute s (.invoke o x k) = execute t (k (Twice.power x f.arm)) := by
  obtain ⟨l,r,_,eq,runEq⟩ := capture repeatAction hit x k
  unfold execute
  rw [runEq,eq,append]
  cases e : f.mode <;> simp [Frame.resume,e,repeatAction,append,run]

theorem shallow (target : Mark h) (m : Nat) (x : Event n h α) :
    cover repeatAction ⟨target,.shallow,m⟩ x = Twice.Events.handle target m x := by
  induction x <;> simp_all only [cover,Twice.Events.handle,repeatAction]

theorem reinstall (target : Mark h) (m : Nat) (x : Event n h α) :
    cover repeatAction ⟨target,.reinstall,m⟩ x = Twice.Events.loop target m x := by
  induction x <;> simp_all only [cover,Twice.Events.loop,repeatAction]

theorem pure (s : Stack h Nat) (x : Trace n α) :
    execute s (lift x) = lift x := by
  induction x with
  | ret => exact ret ..
  | ask _ _ _ ih =>
    unfold execute at *
    simp only [lift,ask,ih]

end Fresh.Effect.Route
