import Fresh.EffectRoutePlan

/-! The unlinked interpreter sees neither the selected arm nor the
    inferred result type. Evaluate a branch condition and build each
    callback once, even when ordinary effects suspend these operations. -/
namespace Fresh.Effect.Route
open Twice (Fn)
open Twice.Events (lift issue)
variable {h n : Nat} {α : Type}

def choose (k : Nat → Event n h α) : Trace n Nat → Event n h α
  | .ret i => k i
  | .ask p x next => .ask p x fun i => choose k (next i)

theorem choose_run (s : Stack h Nat) (e : Trace n Nat) (k : Nat → Event n h α)
    (next : Nat → Trace n α) (ok : ∀ i, execute s (k i) = lift (next i)) :
    execute s (choose k e) = lift (e.bind next) := by
  induction e with
  | ret => exact ok _
  | ask _ _ _ ih =>
    unfold execute at *
    simp only [choose,ask,Trace.bind,lift,ih]

theorem issue_run {s : Stack h Nat} {o f t} (hit : pick o s = some (f,t))
    (e : Trace n (Fn n)) (k : Fn n → Event n h α) (next : Fn n → Trace n α)
    (ok : ∀ g, execute t (k g) = lift (next g)) :
    execute s (issue o k e) = lift (e.bind fun g => next (Twice.power g f.arm)) := by
  induction e with
  | ret => rw [issue,caught hit,ok,Trace.bind]
  | ask _ _ _ ih =>
    unfold execute at *
    simp only [issue,ask,Trace.bind,lift,ih]

namespace Flow
variable {Γ : List Shape} {a : Shape}

def emit {Γ a} (x : Code h Γ a) :
    Layout x.width n → Zone n → Env n Γ → Event n h (Val n a) :=
  match x with
  | .done p => fun s z σ => lift (p.lower.compile s z σ)
  | .install f x => fun s z σ => cover repeatAction f (emit x s z σ)
  | .invoke o f x => fun s z σ =>
    issue o (fun g => emit x (right s) z (σ.put (a := EndoShape) (.ret g)))
      (f.lower.compile (left s) z σ)
  | .branch test p l r => fun s z σ =>
    choose (fun i => if test i then emit l (left (right s)) z σ else emit r (right (right s)) z σ)
      (p.lower.compile (left s) z σ)

def relabel {i j} (eq : i = j) (s : Layout j n) : Layout i n := fun a => s (a.cast eq)

private theorem left_eq {i j k l} (eq : i+j = k+l) (e : i = k) (s : Layout (k+l) n) :
    left (relabel eq s) = relabel e (left s) := by
  funext x
  exact congrArg s (Fin.ext rfl)

private theorem right_eq {i j k l} (eq : i+j = k+l) (e : j = l) (s : Layout (k+l) n) :
    right (relabel eq s) = relabel e (right s) := by
  subst l
  have m := Nat.add_right_cancel eq
  subst k
  rfl

theorem Compiles.correct {x : Code h Γ a} {stack p} (ok : x.Compiles stack p)
    (s : Layout p.sites n) (z) (σ : Env n Γ) :
    execute stack (x.emit (relabel ok.size s) z σ) = lift (p.lower.compile s z σ) := by
  induction ok with
  | done => exact pure _ _
  | install _ ih => exact ih s σ
  | @invoke _ _ o stack f t x j p first next ih =>
    let eq : (Twice.plan p f.arm).sites = p.sites := by
      simp [Twice.plan,Plan.bind,Twice.composePlan,Plan.fn,Twice.sites]
    let sz := congr (congrArg Nat.add eq.symm) next.size
    change execute stack (issue o (fun g => x.emit (right (relabel sz s)) z
      (σ.put (a := EndoShape) (.ret g))) (p.lower.compile (left (relabel sz s)) z σ)) =
      lift (((Twice.plan p f.arm).lower.compile (left s) z σ).bind fun g =>
        j.lower.compile (right s) z (σ.put (a := EndoShape) (.ret g)))
    erw [Twice.plan_run,Trace.assoc,right_eq sz next.size,left_eq sz eq.symm]
    have layout : relabel eq.symm (left s) = left (left s) := by
      funext i
      exact congrArg s (Fin.ext rfl)
    rw [layout]
    exact issue_run ((pick_exact ..).mpr first) _ _
      (fun g => j.lower.compile (right s) z (σ.put (a := EndoShape) (.ret g)))
      (fun _ => ih _ _)
  | @branch _ _ l stack p r q test e yes no ih jh =>
    let both := congr (congrArg Nat.add yes.size) no.size
    let sz := congrArg (e.sites + ·) both
    change execute stack (choose (fun i => if test i then l.emit (left (right (relabel sz s))) z σ
      else r.emit (right (right (relabel sz s))) z σ)
      (e.lower.compile (left (relabel sz s)) z σ)) =
      lift ((e.lower.compile (left s) z σ).bind fun i =>
        if test i then p.lower.compile (left (right s)) z σ else q.lower.compile (right (right s)) z σ)
    erw [left_eq sz rfl,right_eq sz both,left_eq both yes.size,right_eq both no.size]
    apply choose_run
    intro i
    split
    · exact ih _ _
    · exact jh _ _

end Flow
end Fresh.Effect.Route
