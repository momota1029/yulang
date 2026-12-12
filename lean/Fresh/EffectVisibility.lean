import Fresh.EffectCorrect

/-! Visibility along any path of nested boundaries. A glob does not
    undo a previous denial. The theorem also allows repeated sites. -/
namespace Fresh.Effect

abbrev Path (n : Nat) := List (Fin n × Permission)

def descend (p : Zone n) : Path n → Zone n
  | [] => p
  | (b,m) :: rest => descend (enter p b m) rest

def Exposed (path : Path n) (k : Key) := ∀ x ∈ path, x.2.allows k = true

variable {n : Nat} (p : Zone n) (path : Path n) (k : Key)

theorem descends (i) : descend p path k i ≤ p k i := by
  induction path generalizing p with
  | nil => exact Int.le_refl _
  | cons x path ih =>
    obtain ⟨b,m⟩ := x
    apply Int.le_trans (ih (enter p b m))
    unfold enter
    split <;> omega

theorem exposed_exact :
    origin p k = origin (descend p path) k ↔ Exposed path k := by
  induction path generalizing p with
  | nil => simp [descend,Exposed]
  | cons x path ih =>
    obtain ⟨b,m⟩ := x
    rw [descend,Exposed,List.forall_mem_cons]
    constructor
    · intro eq
      have h : m.allows k = true := by
        have le := descends (enter p b m) path k b
        have e := congrArg (fun x => x.weight b) eq
        cases yes : m.allows k with
        | true => rfl
        | false =>
          simp only [enter,yes,and_self,ite_true] at le
          simp only [origin] at e
          omega
      exact ⟨h,(ih _).mp (((visible_exact p k b m).mpr h).symm.trans eq)⟩
    · exact fun ⟨h,t⟩ => ((visible_exact p k b m).mpr h).trans ((ih _).mpr t)

theorem capture_exact (target : Key) :
    move root (descend p path) (origin p k) = raw target ↔
      k = target ∧ Exposed path k := by
  rw [dispatch_iff]
  constructor
  · intro eq
    have same : k = target := congrArg Mark.key eq
    subst target
    exact ⟨rfl,(exposed_exact _ _ _).mp eq⟩
  · rintro ⟨rfl,h⟩; exact (exposed_exact _ _ _).mpr h

def Here (p : Zone n) : Row n := fun o => o = origin p o.key

theorem apart {p : Zone n} {path k} (denied : ¬ Exposed path k)
    {o} (h : Here p o) : o ≠ origin (descend p path) k := by
  rintro rfl
  exact denied ((exposed_exact p path k).mp h.symm)

namespace Trace
variable {α β γ : Type} {p : Zone n} {path : Path n} {k : Key}

theorem skip {t : Trace n α} {row : Row n} {a : α → Prop} (h : t.Fits row a)
    {target : Mark n} (no : ∀ o, row o → o ≠ target)
    (test : Nat → Bool) (value : α → Trace n β) (arm) :
    t.handle target test value arm = t.bind value := by
  induction t with
  | ret => rfl
  | ask o x resume ih =>
    rw [handle,ite_eq_right (fun m => no o h.1 m.1),bind]
    exact congrArg (ask o x) (funext fun i => ih i (h.2 i))

theorem bypass {t : Trace n α} {a : α → Prop} (h : t.Fits (Here p) a)
    (denied : ¬ Exposed path k) (test arm) :
    t.handle (origin (descend p path) k) test .ret arm = t :=
  (skip h (fun _ m => apart denied m) _ _ _).trans t.bind_ret

/-- Only the argument can be intercepted. Resuming after an interception
    still runs the strict function, without reinstalling the handler. -/
theorem split_force (arg : Trace n α) (f : α → Trace n β) {P : β → Prop}
    {row : Row n} {target : Mark n} (owned : ∀ x, (f x).Fits row P)
    (excluded : ∀ o, row o → o ≠ target)
    (test : Nat → Bool) (value : β → Trace n γ) (arm) :
    (force f arg).handle target test value arm =
      arg.handle target test (fun x => (f x).bind value)
        (fun x resume => arm x (fun y => force f (resume y))) := by
  induction arg with
  | ret a => exact skip (owned a) excluded _ _ _
  | ask o x resume ih =>
    simp only [force,bind,handle] at ih ⊢
    split
    · rfl
    · exact congrArg (ask o x) (funext ih)

end Trace
end Fresh.Effect
