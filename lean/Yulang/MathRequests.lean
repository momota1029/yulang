/-! The paper template uses a private request to share a typesetter.
The worker may allocate fresh drawing nodes, emit commands and fail.
The next formula may depend on its answer. -/
namespace Yulang.MathRequests

variable {Q A C S E R : Type}

/-- A finite sequence of typesetting calls interleaved with other work.
The state includes the next drawing id. The trace remains observable on error. -/
abbrev Step (S C E A : Type) := S → S × List C × Except E A

inductive Program (Q A C S E R : Type) where
  | done (r : R)
  | localStep (f : Step S C E Unit) (rest : Program Q A C S E R)
  | formula (q : Q) (k : A → Program Q A C S E R)

def bind (f : Step S C E A) (k : A → Step S C E R) : Step S C E R := fun s =>
  match f s with
  | (t, writes, .error e) => (t, writes, .error e)
  | (t, writes, .ok a) =>
    let (u, more, result) := k a t
    (u, writes ++ more, result)

/-- Inline a fresh copy at each call. -/
def direct (worker : Q → Step S C E A) : Program Q A C S E R → Step S C E R
  | .done r => fun s => (s, [], .ok r)
  | .localStep f p => bind f fun _ => direct worker p
  | .formula q k => bind (worker q) fun a => direct worker (k a)

/-- Run up to the first request. The continuation is shallow. -/
inductive Exit (Q A C S E R : Type) where
  | done (r : R)
  | ask (q : Q) (k : A → Program Q A C S E R)

def expose : Program Q A C S E R → Step S C E (Exit Q A C S E R)
  | .done r => fun s => (s, [], .ok (.done r))
  | .localStep f p => bind f fun _ => expose p
  | .formula q k => fun s => (s, [], .ok (.ask q k))

private theorem bind_assoc {B : Type} (f : Step S C E A) (g : A → Step S C E B)
    (k : B → Step S C E R) :
    bind (bind f g) k = bind f (fun a => bind (g a) k) := by
  funext s
  unfold bind
  obtain ⟨t,xs,w⟩ := f s
  cases w with
  | error => rfl
  | ok a =>
    simp only
    generalize g a t = result
    obtain ⟨u,ys,v⟩ := result
    cases v <;> simp [List.append_assoc]

/-- A single shallow installation, with the handler reinstalled on
the continuation only. The worker uses the surrounding drawing context. -/
def install (worker : Q → Step S C E A) (again : Program Q A C S E R → Step S C E R)
    (p : Program Q A C S E R) : Step S C E R :=
  bind (expose p) fun
    | .done r => fun s => (s, [], .ok r)
    | .ask q k => bind (worker q) fun a => again (k a)

theorem shared (worker : Q → Step S C E A) (run : Program Q A C S E R → Step S C E R) :
    run = install worker run ↔ run = direct worker := by
  have unfoldStep (next : Program Q A C S E R → Step S C E R)
      (f : Step S C E Unit) (p : Program Q A C S E R) :
      install worker next (.localStep f p) = bind f (fun _ => install worker next p) := by
    simp only [install, expose, bind_assoc]
  constructor
  · intro h
    funext p
    induction p with
    | done r => rw [congrFun h]; rfl
    | localStep f p ih =>
      rw [congrFun h, unfoldStep, ← h, ih, direct]
    | formula q k ih =>
      rw [congrFun h]
      change bind (worker q) (fun a => run (k a)) = _
      rw [show (fun a => run (k a)) = _ from funext ih, direct]
  · rintro rfl
    funext p
    induction p with
    | done => rfl
    | localStep f p ih => rw [unfoldStep, direct, ih]
    | formula => rfl

/-- A cached answer includes the next node id, ordered drawing commands and
the result. A failed run cannot be a hit. The caller supplies the initial
state (including the first node id) and the complete measurement request. -/
def replay (worker : Q → Step S C E A)
    (lookup : Q → S → Option (S × List C × A)) (q : Q) : Step S C E A := fun s =>
  match lookup q s with
  | none => worker q s
  | some (t, commands, answer) => (t, commands, .ok answer)

theorem replay_direct (worker : Q → Step S C E A)
    (lookup : Q → S → Option (S × List C × A))
    (valid : ∀ q s t cs a, lookup q s = some (t, cs, a) → worker q s = (t, cs, .ok a))
    (p : Program Q A C S E R) :
    direct (replay worker lookup) p = direct worker p := by
  have identical : replay worker lookup = worker := by
    funext q s
    unfold replay
    cases h : lookup q s with
    | none => rfl
    | some r =>
      obtain ⟨t,cs,a⟩ := r
      exact (valid q s t cs a h).symm
  rw [identical]

end Yulang.MathRequests
