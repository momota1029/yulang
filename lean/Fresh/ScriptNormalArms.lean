import Fresh.ProductMatrix
import Fresh.ScriptFieldHandler

/-! §3b.3–4, §5.2. Compile an ordered list of value arms to the
    normal exit of a shallow handler. A failed guard retries with the
    original input. There is no resumption variable on this exit. -/
namespace Fresh.Effect.Packet.FieldMatch.Normal
open ScriptRows ScriptRows.Clauses ScriptRows.OpenRecord ProductCoverage.Matrix
variable {F V Γ A B C D : Type} {n : Nat}

abbrev Expr := Term Empty Empty

/-- Pass an extended environment to an expression. -/
def pull {Γ B D : Type} : Expr Γ B → (D → Γ) → Expr D B
  | .pure f, g => .pure (f ∘ g)
  | .send o f, g => .send o (f ∘ g)
  | .resume f, g => .resume (f ∘ g)
  | .bind e t, g => .bind (pull e g) (pull t fun p => (g p.1,p.2))
  | .branch f e t, g => .branch (f ∘ g) (pull e g) (pull t g)

theorem pulled (t : Expr Γ B) (f : D → Γ) (d : D) :
    (pull t f).eval (n := n) d = t.eval (f d) := by
  induction t generalizing D with
  | pure | send | resume => rfl
  | bind a b ha hb =>
    unfold Term.eval at *
    simp only [pull,Term.run,ha,hb]
  | branch a b c hb hc =>
    unfold Term.eval at *
    simp only [pull,Term.run,Function.comp_apply,hb,hc]

theorem pull_run (t : Expr Γ B) (f : D → Γ) (d : D) :
    (pull t f).run (n := n) Empty.elim d = t.run Empty.elim (f d) := pulled t f d

structure Arm (F V Γ B : Type) where
  fields : List (Field F V Γ)
  guard : Option (Expr Γ Bool)
  body : Expr Γ B

def read (get : A → F → Option V) (f : Field F V Γ) : Expr (Γ × A) (Option V) :=
  let present := Term.pure fun p : Γ × A => get p.2 f.name
  match f.fallback with
  | none => present
  | some e => .branch (fun p => (get p.2 f.name).isSome) present
      (.bind (pull e Prod.fst) (.pure fun p => some p.2))

def gate (get : A → F → Option V) (guard : Option (Expr Γ Bool)) :
    List (Field F V Γ) → Expr (Γ × A) (Option Γ)
  | [] => match guard with
    | none => .pure fun p => some p.1
    | some g => .bind (pull g Prod.fst) (.pure fun p => if p.2 then some p.1.1 else none)
  | f :: fs => .bind (read get f) (.branch (fun p => p.2.any f.accept)
      (pull (gate get guard fs) fun p => (p.2.elim p.1.1 (f.bind p.1.1),p.1.2))
      (.pure fun _ => none))

def compile (get : A → F → Option V) (miss : Γ × A → B) :
    List (Arm F V Γ B) → Expr (Γ × A) B
  | [] => .pure miss
  | a :: as => .bind (gate get a.guard a.fields) (.branch (fun p => p.2.isSome)
      (pull a.body fun p => p.2.getD p.1.1) (pull (compile get miss as) Prod.fst))

def Always (t : Trace n C) (p : C → Prop) := t.Fits (fun _ => True) p

/-- Every resumption of this default must lead to an accepted value.
    A known part of a product can suffice even if another part suspends. -/
def Covered (r : F → Option V) (f : Field F V Γ) : Prop :=
  match r f.name with
  | some x => f.accept x
  | none => match f.fallback with
    | none => False
    | some t => ∀ n env, Always (t.eval (n := n) env) fun v => f.accept v = true

theorem Always.bind {t : Trace n C} {u : C → Trace n D} {p : C → Prop} {q : D → Prop}
    (h : Always t p) (next : ∀ x, p x → Always (u x) q) : Always (t.bind u) q :=
  (Trace.Fits.bind h next).mono (fun _ _ => trivial) (fun _ => id)

theorem everything (t : Trace n C) : Always t (fun _ => True) := by
  induction t with
  | ret => trivial
  | ask o x k ih => exact ⟨trivial,ih⟩

theorem reads (get : A → F → Option V) (env : Γ) (x : A) (f : Field F V Γ)
    (ok : Covered (get x) f) :
    Always ((read get f).eval (n := n) (env,x)) (fun v => v.any f.accept = true) := by
  unfold Covered at ok
  cases m : get x f.name with
  | some v =>
    simp [m] at ok
    cases d : f.fallback <;>
      simp [read,Term.eval,Term.run,d,m,Always,Trace.Fits,ok]
  | none =>
    cases d : f.fallback with
    | none => simp [m,d] at ok
    | some t =>
      simp only [m,d] at ok
      simp only [read,d,Term.eval,Term.run,m,Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [pull_run]
      exact (ok n env).bind fun _ h => h

theorem passes (get : A → F → Option V) (env : Γ) (x : A) (fs : List (Field F V Γ))
    (ok : ∀ f ∈ fs, Covered (get x) f) :
    Always ((gate get none fs).eval (n := n) (env,x)) (fun m => m.isSome = true) := by
  induction fs generalizing env with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forall_mem_cons] at ok
    rw [gate]
    apply (reads get env x f ok.1).bind
    intro m yes
    simp only [Term.run,yes,ite_true]
    rw [pull_run]
    exact ih _ ok.2


theorem Always.bind_eq {p : C → Prop} {t : Trace n C} (ok : Always t p)
    {l r : C → Trace n B} (eq : ∀ c, p c → l c = r c) : t.bind l = t.bind r := by
  induction t with
  | ret v => exact eq v ok
  | ask o x k ih => exact congrArg (Trace.ask o x) (funext fun y => ih y (ok.2 y))

theorem no_miss (get : A → F → Option V) (env : Γ) (x : A)
    (arms : List (Arm F V Γ B)) (l r : Γ × A → B)
    (witness : ∃ a ∈ arms, a.guard = none ∧ ∀ f ∈ a.fields, Covered (get x) f) :
    (compile get l arms).eval (n := n) (env,x) = (compile get r arms).eval (env,x) := by
  induction arms with
  | nil => simp at witness
  | cons a as ih =>
    have ok : Always ((gate get a.guard a.fields).eval (n := n) (env,x))
        (fun m => m.isSome = true ∨
          ∃ b ∈ as, b.guard = none ∧ ∀ f ∈ b.fields, Covered (get x) f) := by
      obtain ⟨b,mem,g,h⟩ := witness
      rcases List.mem_cons.mp mem with eq|mem
      · subst b
        rw [g]
        exact Trace.Fits.mono (passes get env x a.fields h) (fun _ => id) fun _ t => .inl t
      · exact Trace.Fits.mono (everything _) (fun _ => id) fun _ _ => .inr ⟨b,mem,g,h⟩
    rw [compile,compile]
    apply ok.bind_eq
    intro m good
    simp only [Term.run,pull_run]
    split
    · rfl
    · exact ih (good.resolve_left (by assumption))

/-- Correspondence of the normalized columns with typed,
    ordered source fields. Only one direction is needed for safety. -/
def Reflects (get : A → F → Option V) (arms : List (Arm F V Γ B))
    (cols : List (Axis (Arm F V Γ B))) (encode : A → ProductCoverage.Matrix.Input cols) :=
  ∀ x a, a ∈ arms → Matches cols a (encode x) → ∀ f ∈ a.fields, Covered (get x) f

variable (get : A → F → Option V) (arms : List (Arm F V Γ B))
    (cols : List (Axis (Arm F V Γ B))) (encode : A → ProductCoverage.Matrix.Input cols)
    (reflects : Reflects get arms cols encode)
    (covered : unguarded cols arms (fun a => a.guard.isSome) = true)
theorem exhaustive_run {K W : Type}
    (witness : ∀ x, ∃ a ∈ arms, a.guard = none ∧ ∀ f ∈ a.fields, Covered (get x) f)
    (p : Handler K W Γ A B) (l r : Γ × A → B) (env : Γ) :
    ({p with value := compile get l arms}).run (n := n) env =
      ({p with value := compile get r arms}).run env := by
  have choose (v : Expr (Γ × A) B) (o : Mark n) (x : Nat) (k : Kont n A)
      (next : Trace n B) (ops : List (FieldMatch.Arm K W Γ A B)) :
      ({p with value := v}).choose env o x k next ops = p.choose env o x k next ops := by
    induction ops with
    | nil => rfl
    | cons a as ih => simp only [Handler.choose,ih]
  unfold Handler.run
  generalize p.action.eval (n := n) env = t
  induction t with
  | ret x => exact no_miss get env x arms l r (witness x)
  | ask o x k ih => simp only [Handler.handle,choose,ih]

include reflects covered in
theorem independent (p : Handler F V Γ A B) (l r : Γ × A → B) (env : Γ) :
    ({p with value := compile get l arms}).run (n := n) env =
      ({p with value := compile get r arms}).run env := by
  apply exhaustive_run
  intro x
  obtain ⟨a,m,g,h⟩ := (coverage ..).mp covered (encode x)
  exact ⟨a,m,by simpa using g,reflects x a m h⟩

include reflects covered in
theorem inferred (p : Handler F V Γ A B) (l r : Γ × A → B)
    {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table) (base : Context α)
    (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : ({p with value := compile get l arms}).infer ts base e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    (({p with value := compile get r arms}).run env).Fits
      (fun z => upper (release z)) (fun _ => True) := by
  rw [← independent get arms cols encode reflects covered p l r]
  exact Handler.inferred _ ts base e need src allow ρ localOp declared built offer env

end Fresh.Effect.Packet.FieldMatch.Normal
