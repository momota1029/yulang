import Fresh.ScriptStateRows

/-! §5.2–5.5. Reinstalling around a continuation followed by a pure
    computation. Each shot adds its own frame after the captured frames.
    The action and the value arm may have different result types. -/
namespace Fresh.Effect.ScriptRows.Context
open ScriptHandlerState StateRows CollectorCheck

variable {A B : Type} {n : Nat}

inductive Arm (A B : Type) where
  | done (v : B)
  | send (op : Key) (x : Nat) (next : Nat → Arm A B)
  | bare (a : Nat) (next : A → Arm A B)
  | install (a : Nat) (after : A → A) (next : B → Arm A B)

structure Decl (A B : Type) where
  test : Key → Nat → Bool
  value : A → B
  arm : Key → Nat → Arm A B

def Arm.eval (k : Nat → Trace n A) (again : Nat → (A → A) → Trace n B) :
    Arm A B → Trace n B
  | .done v => .ret v
  | .send op x next => .ask (raw op) x fun a => (next a).eval k again
  | .bare a next => (k a).bind fun v => (next v).eval k again
  | .install a f next => (again a f).bind fun v => (next v).eval k again

def post (f : A → A) (t : Trace n A) := t.bind (.ret ∘ f)

variable (d : Decl A B)

def handle : Trace n A → (A → A) → Trace n B
  | .ret v, f => .ret (d.value (f v))
  | .ask o x k, f =>
    if decide (o = raw o.key) && d.test o.key x then
      (d.arm o.key x).eval (fun a => post f (k a))
        (fun a g => handle (k a) (g ∘ f))
    else .ask o x fun a => handle (k a) f

theorem compose (t : Trace n A) (f g : A → A) :
    handle d (post f t) g = handle d t (g ∘ f) := by
  induction t generalizing g with
  | ret => rfl
  | ask op x k ih =>
    simp only [post,Trace.bind,handle,Trace.assoc,Function.comp_apply]
    split
    · have eq : (fun a h => handle d (post f (k a)) (h ∘ g)) =
          (fun a h => handle d (k a) (h ∘ (g ∘ f))) :=
        funext fun a => funext fun h => ih a _
      exact congrArg ((d.arm op.key x).eval _) eq
    · exact congrArg (Trace.ask op x) (funext fun a => ih a _)

def catchAction (t : Trace n A) := handle d t id

/-- The arm sees the bare continuation. Only an explicit installation
    starts a new catch around the whole transformed computation. -/
theorem unfold_request (o : Mark n) (x : Nat) (k : Nat → Trace n A) :
    catchAction d (.ask o x k) =
      if decide (o = raw o.key) && d.test o.key x then
        (d.arm o.key x).eval k (fun a f => catchAction d (post f (k a)))
      else .ask o x fun a => catchAction d (k a) := by
  have e (a : Nat) : post id (k a) = k a := Trace.bind_ret _
  unfold catchAction
  rw [handle]
  simp only [e,compose,Function.id_comp,Function.comp_id]

abbrev Frames (A : Type) := List (A → A)

def applyFrames (fs : Frames A) (v : A) := fs.foldl (fun x f => f x) v

def Arm.lower (fs : Frames A) : Arm A B → Code 1 (Frames A) A B
  | .done v => .done v
  | .send op x next => .send op x fun a => (next a).lower fs
  | .bare a next => .bare a fun v => (next (applyFrames fs v)).lower fs
  | .install a f next => .again a (fun _ => fs ++ [f]) fun v => (next v).lower fs

def program : Program 1 (Frames A) A B where
  matchesOp op x _ := d.test op x
  value v s := d.value (applyFrames (s 0) v)
  arm op x s := (d.arm op x).lower (s 0)

theorem simulate (t : Trace n A) (s : Args 1 (Frames A)) :
    run ((program d).handler n) t s = handle d t (applyFrames (s 0)) := by
  induction t generalizing s with
  | ret => rfl
  | ask o x k ih =>
    rw [run,handle]
    change (if decide (o = raw o.key) && d.test o.key x then _ else _) = _
    split
    · let fs := s 0
      suffices ∀ c : Arm A B, (c.lower fs).eval k
            (fun a next => run ((program d).handler n) (k a) next) =
          c.eval (fun a => post (applyFrames fs) (k a))
            (fun a g => handle d (k a) (g ∘ applyFrames fs)) from this _
      intro c
      induction c with
      | done => rfl
      | send _ _ _ step => simp only [Arm.lower,Code.eval,Arm.eval,step]
      | bare a _ step =>
        simp only [Arm.lower,Code.eval,Arm.eval,post,Trace.assoc,Trace.bind,
          Function.comp_apply,step]
      | install a f _ step =>
        have push : applyFrames (fs ++ [f]) = f ∘ applyFrames fs := by
          funext v
          simp [applyFrames,List.foldl_append]
        simp only [Arm.lower,Code.eval,Arm.eval,step]
        rw [ih,push]
    · exact congrArg (Trace.ask o x) (funext fun a => ih a s)

variable (r : StateRows.Report)

def Arm.valid : Arm A B → Prop
  | .done _ => True
  | .send op _ next => op ∈ r.emitted.map key ∧ ∀ x, (next x).valid
  | .bare _ next => r.excluded = [] ∧ ∀ x, (next x).valid
  | .install _ _ next => ∀ x, (next x).valid

def Valid :=
  (∀ o ∈ r.excluded.map key, ∀ x, d.test o x = true) ∧
  (∀ o x, d.test o x = true → (d.arm o x).valid r)

theorem lower_valid (ok : Valid d r) : (program d).Valid r := by
  refine ⟨fun o m x _ => ok.1 o m x,?_⟩
  intro o x s hit
  suffices ∀ c : Arm A B, c.valid r → (c.lower (s 0)).valid r from this _ (ok.2 o x hit)
  intro c
  induction c with
  | done => exact fun _ => True.intro
  | send _ _ _ ih => exact fun h => ⟨h.1,fun v => ih v (h.2 v)⟩
  | bare _ _ ih => exact fun h => ⟨h.1,fun v => ih _ (h.2 _)⟩
  | install _ _ _ ih => exact fun h v => ih v (h v)

def interpret (t : Trace n A) :=
  Collect.moveMarks release (catchAction d (Collect.moveMarks (admit r.mask) t))

theorem correspondence (base : Nat) (cells : ScriptHandler.Cells (Frames A))
    (empty : cells base = []) (t : Trace n A) :
    (program d).execute r base cells t = interpret d r t := by
  rw [Program.execute,ScriptHandlerState.compile,simulate]
  have eq : applyFrames (load (w := 1) base cells 0) = id := by
    change applyFrames (cells (base + 0)) = id
    rw [Nat.add_zero,empty]
    rfl
  rw [eq]
  rfl

def Covers (input output : Row n) :=
  ∀ t, safe input t → safe output (interpret d r t)

theorem sound (graph : r.check = true) (ok : Valid d r) (input : Row n) :
    Covers d r input (r.forced r.result input) := by
  intro t ht
  rw [← correspondence d r 0 (fun _ => []) rfl]
  exact (program d).execution r graph (lower_valid d r ok) input _ _ t ht

/-- With no new arm effects, a request that can miss for some payload
    witnesses the necessity of its residual. A protected mark always
    misses, regardless of the choice of reply or postprocessing. -/
theorem principal (graph : r.check = true) (ok : Valid d r) (quiet : r.emitted = [])
    (exactMask : ∀ o, r.mask.allows o = true → o ∉ r.excluded.map key →
      ∃ x, d.test o x = false) (v : A) (input output : Row n) :
    Covers d r input output ↔ ∀ o, r.forced r.result input o → output o := by
  refine ⟨?_,fun inc t ht => (sound d r graph ok input t ht).mono inc (fun _ => id)⟩
  intro all o mem
  rw [r.exact graph] at mem
  rcases mem with ⟨inside,keep⟩ | ⟨_,no,_⟩
  · let m := admit r.mask o
    have miss : ∃ x, ¬(decide (m = raw m.key) && d.test m.key x) = true := by
      by_cases e : m = raw m.key
      · obtain ⟨eq,allow⟩ := (admit_raw ..).mp e
        obtain ⟨x,h⟩ := exactMask _ allow (fun mem => keep _ mem eq)
        exact ⟨x,by simp [h]⟩
      · exact ⟨0,by simp [e]⟩
    obtain ⟨x,h⟩ := miss
    have out := all (.ask o x fun _ => .ret v) ⟨inside,fun _ => True.intro⟩
    rw [interpret,Collect.moveMarks,unfold_request,ite_eq_right h,Collect.moveMarks,Collect.moveMarks,
      release_admit] at out
    exact out.1
  · simp [quiet] at no

end Fresh.Effect.ScriptRows.Context
