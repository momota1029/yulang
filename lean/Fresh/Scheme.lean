import Fresh.Search

namespace Fresh

/-- Slots are numbered in preorder. Only lambda binders consume slots. -/
def Raw.slots : Raw → Nat
  | .var _ | .lit _ => 0
  | .lam b => 1 + b.slots
  | .app f a => f.slots + a.slots
  | .record _ v | .get v _ => v.slots
  | .branch c a b => c.slots + a.slots + b.slots

abbrev Assignment := Nat → Input

/-- Result expressions over type variables. Partial operations carry separate guards. -/
inductive Symbolic where
  | ground (t : Ty)
  | param (n : Nat)
  | arr (n : Nat) (body : Symbolic)
  | field (k : String) (value : Symbolic)
  | join (a b : Symbolic)
  | result (fn arg : Symbolic)
  | select (k : String) (receiver : Symbolic)
  deriving Repr

def Symbolic.eval (σ : Assignment) : Symbolic → Ty
  | .ground t => t
  | .param n => (σ n).ty
  | .arr n b => .arr (σ n) (b.eval σ)
  | .field k v => .field k (v.eval σ)
  | .join a b => .join (a.eval σ) (b.eval σ)
  | .result f a => (invoke (a.eval σ) (f.eval σ)).getD .never
  | .select k a => (project k (a.eval σ)).getD .never

inductive Constraint where
  | impossible
  | boolean (t : Symbolic)
  | callable (fn arg : Symbolic)
  | has (k : String) (receiver : Symbolic)
  deriving Repr

def Constraint.check (σ : Assignment) : Constraint → Bool
  | .impossible => false
  | .boolean t => accepts (t.eval σ) (.atom .bool)
  | .callable f a => accepts (f.eval σ) (.call (a.eval σ) .any)
  | .has k a => accepts (a.eval σ) (.field k .any)

structure Output where
  body : Symbolic
  constraints : List Constraint
  deriving Repr

def Output.run (σ : Assignment) (o : Output) : Option Ty :=
  if o.constraints.all (Constraint.check σ) then some (o.body.eval σ) else none

def generate (Δ : List Symbolic) (n : Nat) : Raw → Output
  | .var i => match Δ[i]? with
    | some t => ⟨t, []⟩
    | none => ⟨.ground .never, [.impossible]⟩
  | .lit b => ⟨.ground (.atom b), []⟩
  | .lam b =>
    let o := generate (.param n :: Δ) (n+1) b
    ⟨.arr n o.body, o.constraints⟩
  | .app f a =>
    let x := generate Δ n f
    let y := generate Δ (n + f.slots) a
    ⟨.result x.body y.body, x.constraints ++ y.constraints ++ [.callable x.body y.body]⟩
  | .record k v =>
    let x := generate Δ n v
    ⟨.field k x.body, x.constraints⟩
  | .get a k =>
    let x := generate Δ n a
    ⟨.select k x.body, x.constraints ++ [.has k x.body]⟩
  | .branch c a b =>
    let g := generate Δ n c
    let x := generate Δ (n + c.slots) a
    let y := generate Δ (n + c.slots + a.slots) b
    ⟨.join x.body y.body, g.constraints ++ [.boolean g.body] ++ x.constraints ++ y.constraints⟩

structure Scheme where
  arity : Nat
  output : Output
  deriving Repr

def synth (Γ : Env) (e : Raw) : Scheme :=
  ⟨e.slots, generate (Γ.map Symbolic.ground) 0 e⟩

def assign (xs : List Input) : Assignment := fun i => xs[i]?.getD .any

def Scheme.instantiate (s : Scheme) (xs : List Input) : Option Ty :=
  if xs.length = s.arity then s.output.run (assign xs) else none

def Scheme.Instance (s : Scheme) (t : Ty) : Prop :=
  ∃ xs u, s.instantiate xs = some u ∧ Below u t

def decorate (σ : Assignment) (n : Nat) : Raw → Expr
  | .var i => .var i
  | .lit b => .lit b
  | .lam b => .lam (σ n) (decorate σ (n+1) b)
  | .app f a => .app (decorate σ n f) (decorate σ (n + f.slots) a)
  | .record k v => .record k (decorate σ n v)
  | .get a k => .get (decorate σ n a) k
  | .branch c a b => .branch (decorate σ n c) (decorate σ (n + c.slots) a)
      (decorate σ (n + c.slots + a.slots) b)

private theorem callable_iff (u s : Ty) :
    accepts s (.call u .any) = (invoke u s).isSome := by
  have h := invoke_ok u s
  cases he : invoke u s with
  | none => simpa [he] using h
  | some t =>
    rw [he] at h
    exact (h .any).trans (any_ok t)

private theorem has_iff (k : String) (s : Ty) :
    accepts s (.field k .any) = (project k s).isSome := by
  have h := project_ok k s
  cases he : project k s with
  | none => simpa [he] using h
  | some t =>
    rw [he] at h
    exact (h .any).trans (any_ok t)

theorem generate_eq (σ : Assignment) (Δ : List Symbolic) (n : Nat) (e : Raw) :
    (generate Δ n e).run σ = infer (Δ.map (Symbolic.eval σ)) (decorate σ n e) := by
  induction e generalizing Δ n with
  | var i =>
    cases h : Δ[i]? <;> simp [generate, decorate, infer, Output.run, Constraint.check, h]
  | lit => rfl
  | lam b ih =>
    simp only [generate, decorate, infer]
    rw [← show _ = infer ((σ n).ty :: Δ.map (Symbolic.eval σ)) (decorate σ (n+1) b)
      from ih (.param n :: Δ) (n+1)]
    simp [Output.run, Symbolic.eval]
    split <;> rfl
  | record k v ih =>
    simp only [generate, decorate, infer, ← ih]
    simp [Output.run, Symbolic.eval]
    split <;> rfl
  | get a k ih =>
    simp only [generate, decorate, infer, ← ih]
    simp only [Output.run, List.all_append, List.all_cons, List.all_nil,
      Constraint.check, Symbolic.eval, has_iff]
    cases (generate Δ n a).constraints.all (Constraint.check σ) <;>
      simp <;> cases project k ((generate Δ n a).body.eval σ) <;> rfl
  | app f a fi ai =>
    simp only [generate, decorate, infer, ← fi, ← ai]
    simp only [Output.run, List.all_append, List.all_cons, List.all_nil,
      Constraint.check, Symbolic.eval, callable_iff]
    cases (generate Δ n f).constraints.all (Constraint.check σ) <;>
      cases (generate Δ (n + f.slots) a).constraints.all (Constraint.check σ) <;>
      simp <;> cases invoke ((generate Δ (n + f.slots) a).body.eval σ)
        ((generate Δ n f).body.eval σ) <;> rfl
  | branch c a b ci ai bi =>
    simp only [generate, decorate, infer, ← ci, ← ai, ← bi]
    simp only [Output.run, List.all_append, List.all_cons, List.all_nil,
      Constraint.check, Symbolic.eval]
    cases (generate Δ n c).constraints.all (Constraint.check σ) <;>
      cases h : accepts ((generate Δ n c).body.eval σ) (.atom .bool) <;>
      cases (generate Δ (n + c.slots) a).constraints.all (Constraint.check σ) <;>
      cases (generate Δ (n + c.slots + a.slots) b).constraints.all (Constraint.check σ) <;>
      simp [guard, failure, h]

theorem decorated_mem (xs : List Input) (e : Raw) (n : Nat)
    (bound : n + e.slots ≤ xs.length) :
    decorate (assign xs) n e ∈ choices xs e := by
  induction e generalizing n with
  | var | lit => simp [decorate, choices]
  | lam b ih =>
    simp [Raw.slots] at bound
    have mem : assign xs n ∈ xs := by
      have h : n < xs.length := by omega
      simp [assign, List.getElem?_eq_getElem h]
    simp [decorate, choices, mem, ih (n+1) (by omega)]
  | app f a fi ai =>
    simp [Raw.slots] at bound
    simp [decorate, choices, fi n (by omega), ai (n+f.slots) (by omega)]
  | record k a ih | get a k ih =>
    simp [decorate, choices, ih n bound]
  | branch c a b ci ai bi =>
    simp [Raw.slots] at bound
    simp only [decorate, choices, List.mem_flatMap, List.mem_map]
    exact ⟨_, ci n (by omega), _, ai (n+c.slots) (by omega),
      _, bi (n+c.slots+a.slots) (by omega), rfl⟩

theorem realizable {xs : List Input} {x : Expr} {e : Raw} (h : x ∈ choices xs e) :
    ∃ ys : List Input, ys ⊆ xs ∧ ys.length = e.slots ∧ ∀ pre post : List Input,
      decorate (assign (pre ++ ys ++ post)) pre.length e = x := by
  induction e generalizing x with
  | var | lit =>
    simp [choices] at h
    subst x
    exact ⟨[], by simp, rfl, fun _ _ => rfl⟩
  | record k a ih | get a k ih =>
    simp [choices] at h
    obtain ⟨_, ha, rfl⟩ := h
    obtain ⟨q, sq, lq, eq⟩ := ih ha
    exact ⟨q, sq, lq, by intros; simp only [decorate, eq]⟩
  | lam b ih =>
    simp [choices] at h
    obtain ⟨i, mi, _, hb, rfl⟩ := h
    obtain ⟨q, sq, lq, eq⟩ := ih hb
    refine ⟨i :: q, List.cons_subset.mpr ⟨mi, sq⟩, by simp [Raw.slots, lq, Nat.add_comm], ?_⟩
    intro pre post
    have hi : assign (pre ++ i :: q ++ post) pre.length = i := by
      simp [assign]
    simp only [decorate, hi]
    simpa [List.append_assoc] using congrArg (Expr.lam i) (eq (pre ++ [i]) post)
  | app f a fi ai =>
    simp [choices] at h
    obtain ⟨_, hf, _, ha, rfl⟩ := h
    obtain ⟨q, sq, lq, eq⟩ := fi hf
    obtain ⟨r, sr, lr, er⟩ := ai ha
    refine ⟨q ++ r, fun _ h => (List.mem_append.mp h).elim (fun z => sq z) (fun z => sr z), by simp [Raw.slots, lq, lr], ?_⟩
    intro pre post
    simp only [decorate, Expr.app.injEq]
    exact ⟨by simpa [List.append_assoc] using eq pre (r ++ post),
      by simpa [List.append_assoc, lq] using er (pre ++ q) post⟩
  | branch c a b ci ai bi =>
    simp [choices] at h
    obtain ⟨_, hc, _, ha, _, hb, rfl⟩ := h
    obtain ⟨q, sq, lq, eq⟩ := ci hc
    obtain ⟨r, sr, lr, er⟩ := ai ha
    obtain ⟨s, ss, ls, es⟩ := bi hb
    refine ⟨q ++ r ++ s, fun _ h => (List.mem_append.mp h).elim
      (fun u => (List.mem_append.mp u).elim (fun z => sq z) (fun z => sr z)) (fun z => ss z), by simp [Raw.slots, lq, lr, ls, Nat.add_assoc], ?_⟩
    intro pre post
    simp only [decorate, Expr.branch.injEq]
    exact ⟨by simpa [List.append_assoc] using eq pre (r ++ s ++ post),
      by simpa [List.append_assoc, lq] using er (pre ++ q) (s ++ post),
      by simpa [List.append_assoc, lq, lr, Nat.add_assoc] using es (pre ++ q ++ r) post⟩

theorem instantiate_eq (Γ e xs) (len : List.length xs = Raw.slots e) :
    (synth Γ e).instantiate xs = infer Γ (decorate (assign xs) 0 e) := by
  simp [Scheme.instantiate, synth, len, generate_eq, List.map_map,
    Function.comp_def, Symbolic.eval]

theorem synth_sound {Γ e xs u} (h : (synth Γ e).instantiate xs = some u) :
    Derives (fun _ => True) Γ e u := by
  have len : xs.length = e.slots := by
    apply Decidable.byContradiction
    intro ne
    simp [Scheme.instantiate, synth, ne] at h
  rw [instantiate_eq Γ e xs len] at h
  exact erase (sound h) (decorated_mem xs e 0 (by simp [len])) (fun _ _ => trivial)

theorem synth_complete {Γ e t} (h : Derives (fun _ => True) Γ e t) :
    (synth Γ e).Instance t := by
  obtain ⟨p, _, gen⟩ := elaborate h
  obtain ⟨x, mem, tx⟩ := gen p (fun _ hi => hi)
  obtain ⟨xs, _, len, eq⟩ := realizable mem
  have same : decorate (assign xs) 0 e = x := by simpa using eq [] []
  obtain ⟨u, hu, le⟩ := complete tx
  exact ⟨xs, u, by rw [instantiate_eq Γ e xs len, same, hu], le⟩

theorem synth_principal (Γ e t) :
    Derives (fun _ => True) Γ e t ↔ (synth Γ e).Instance t :=
  ⟨synth_complete, fun ⟨_, _, h, le⟩ => .widen (synth_sound h) le⟩

def Scheme.Satisfiable (s : Scheme) : Prop :=
  ∃ xs : List Input, xs.length = s.arity ∧
    s.output.constraints.all (Constraint.check (assign xs)) = true

theorem synth_satisfiable (Γ e) :
    (synth Γ e).Satisfiable ↔ ∃ t, Derives (fun _ => True) Γ e t := by
  constructor
  · rintro ⟨xs, len, valid⟩
    exact ⟨(synth Γ e).output.body.eval (assign xs),
      synth_sound (xs := xs) (by simp [Scheme.instantiate, Output.run, len, valid])⟩
  · rintro ⟨t, ht⟩
    obtain ⟨xs, u, h, _⟩ := synth_complete ht
    refine ⟨xs, ?_⟩
    unfold Scheme.instantiate Output.run at h
    split at h
    · split at h
      · exact ⟨by assumption, by assumption⟩
      · contradiction
    · contradiction

theorem small_choices {Γ e t} (h : Derives (fun _ => True) Γ e t) :
    ∃ xs : List Input, xs.length = e.slots ∧ ∃ x ∈ choices xs e, ∃ u, infer Γ x = some u := by
  obtain ⟨xs, u, ok, _⟩ := synth_complete h
  have len : xs.length = e.slots := by
    by_cases he : xs.length = e.slots
    · exact he
    · simp [Scheme.instantiate, synth, he] at ok
  rw [instantiate_eq Γ e xs len] at ok
  exact ⟨xs, len, _, decorated_mem xs e 0 (by simp [len]), u, ok⟩

end Fresh
