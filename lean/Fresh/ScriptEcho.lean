import Fresh.EffectEchoRank

/-! §5.1. For an operation-local α → α, keep the evaluated argument
    in the caller. An arm can choose how often to resume. Every
    well-typed payload selection supplies the caller's own argument.
    The machine can therefore communicate unit in both directions. -/
namespace Fresh.Effect.Echo.Script
open Interval

/-- The state can include output and the last result. Both arms of
    a conditional are checked, including paths skipped by execution. -/
inductive Body (σ A : Type) where
  | done
  | step (f : σ → σ) (next : Body σ A)
  | branch (test : σ → Bool) (yes no : Body σ A)
  | resume (arg : A) (next : Body σ A)

variable {σ : Type}

def run {A} (k : A → σ → σ) : Body σ A → σ → σ
  | .done, s => s
  | .step f rest, s => run k rest (f s)
  | .branch test a b, s => if test s then run k a s else run k b s
  | .resume x rest, s => run k rest (k x s)

def erase : Body σ (Pick 0) → Body σ Unit
  | .done => .done
  | .step f rest => .step f (erase rest)
  | .branch test a b => .branch test (erase a) (erase b)
  | .resume _ rest => .resume () (erase rest)

def check : Body σ (Pick 0) → Bool
  | .done => true
  | .step _ rest => check rest
  | .branch _ a b => check a && check b
  | .resume p rest => p.origin.isNone && check rest

def Generic (v : Center.Declarations) : Body σ (Pick 0) → Prop
  | .done => True
  | .step _ rest => Generic v rest
  | .branch _ a b => Generic v a ∧ Generic v b
  | .resume p rest => RankTwo.generic v (Arm.resume p).record = true ∧ Generic v rest

theorem rank (v) (b : Body σ (Pick 0)) : check b = true ↔ Generic v b := by
  induction b with
  | done => simp [check,Generic]
  | step _ _ ih => exact ih
  | branch _ _ _ l r => simp only [check,Generic,Bool.and_eq_true,l,r]
  | resume p rest ih =>
    rw [check,Generic,Bool.and_eq_true,ih,← Arm.fast_rank]
    rfl

def shots {A} : Body σ A → Nat
  | .done => 0
  | .step _ rest => shots rest
  | .branch _ l r => max (shots l) (shots r)
  | .resume _ rest => shots rest + 1

theorem count (b : Body σ (Pick 0)) : shots (erase b) = shots b := by
  induction b <;> simp_all [erase,shots]

/-- The caller freezes x before dispatch. Each invocation of k receives
    the same x, even when previous invocations changed the shared state. -/
theorem simulate {α : Type} (x : α) (lit : Base → α) (k : α → σ → σ)
    (b : Body σ (Pick 0)) (ok : check b = true) (s : σ) :
    run (fun p : Pick 0 => k (p.eval x lit Fin.elim0)) b s =
      run (fun _ => k x) (erase b) s := by
  induction b generalizing s with
  | done => rfl
  | step f _ ih => exact ih ok (f s)
  | branch t a b l r =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [run,erase,l ha,r hb]
  | resume p rest ih =>
    obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp ok
    have e : p.origin = none := Option.isNone_iff_eq_none.mp hp
    rw [run,erase,run,Pick.selection p x lit,e,Option.elim_none]
    exact ih hr (k x s)

theorem compile {α : Type} (v) (x : α) (lit : Base → α) (k : α → σ → σ)
    (b : Body σ (Pick 0)) (ok : Generic v b) :
    shots (erase b) = shots b ∧
    run (fun p : Pick 0 => k (p.eval x lit Fin.elim0)) b = run (fun _ => k x) (erase b) :=
  ⟨count b,funext (simulate x lit k b ((rank v b).mpr ok))⟩

end Fresh.Effect.Echo.Script
