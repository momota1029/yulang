import Fresh.EffectArgsEval

/-! Pattern defaults run on absence. The context includes only
    earlier bindings. A miss keeps the effects of the prefix. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Eval

structure Binding (A V S : Type) where
  param : Param A
  name : Nat
  rhs : Row V → Expr S V

variable {A V S : Type}

def select (b : Binding A V S) (r env : Row V) (s : S) : Option V × S :=
  match r b.param.label with
  | some v => (some v,s)
  | none =>
    match b.param.fallback with
    | none => (none,s)
    | some _ =>
      let (v,t) := b.rhs env s
      (some v,t)

def bind (r : Row V) : List (Binding A V S) → Row V → S → Option (Row V) × S
  | [], env, s => (some env,s)
  | b :: bs, env, s =>
    match select b r env s with
    | (none,t) => (none,t)
    | (some v,t) => bind r bs (overlay (single b.name v) env) t

theorem supplied (b : Binding A V S) (r bs env s v) (h : r b.param.label = some v) :
    bind r (b :: bs) env s = bind r bs (overlay (single b.name v) env) s := by
  simp only [bind,select,h]

theorem missing (b : Binding A V S) (r bs env s d)
    (h : r b.param.label = none) (e : b.param.fallback = some d) :
    bind r (b :: bs) env s =
      bind r bs (overlay (single b.name (b.rhs env s).1) env) (b.rhs env s).2 := by
  simp only [bind,select,h,e]

theorem miss (b : Binding A V S) (r bs env s)
    (h : r b.param.label = none) (e : b.param.fallback = none) :
    bind r (b :: bs) env s = (none,s) := by
  simp only [bind,select,h,e]

theorem succeeds (r : Row V) (bs : List (Binding A V S)) (env s) :
    (bind r bs env s).1.isSome = true ↔
      ∀ b ∈ bs, r b.param.label = none → b.param.fallback.isSome = true := by
  induction bs generalizing env s with
  | nil => simp [bind]
  | cons b bs ih =>
    rw [List.forall_mem_cons]
    cases h : r b.param.label with
    | some v => simp [supplied b _ _ _ _ v h,ih]
    | none =>
      cases d : b.param.fallback with
      | none => simp [miss b _ _ _ _ h d]
      | some x => simp [missing b _ _ _ _ x h d,ih]

def extend (Γ : Row A) (b : Binding A V S) :=
  overlay (single b.name b.param.binder) Γ

def scope (Γ : Row A) (bs : List (Binding A V S)) := bs.foldl extend Γ

/-- A runtime record has the declared fields, and can have extras. -/
def Covers (holds : A → V → Prop) (Γ : Row A) (env : Row V) :=
  ∀ i a, Γ i = some a → ∃ v, env i = some v ∧ holds a v

def Defaults (holds : A → V → Prop) (Γ : Row A) : List (Binding A V S) → Prop
  | [] => True
  | b :: bs =>
    (∀ d, b.param.fallback = some d → ∀ env, Covers holds Γ env → ∀ s,
      holds d (b.rhs env s).1) ∧ Defaults holds (extend Γ b) bs

theorem covers_extend {holds : A → V → Prop} {Γ env} (h : Covers holds Γ env)
    (b : Binding A V S) {v} (k : holds b.param.binder v) :
    Covers holds (extend Γ b) (overlay (single b.name v) env) := by
  intro i a ha
  by_cases e : b.name = i
  · simp [extend,overlay,single,e] at ha ⊢
    exact ha ▸ k
  · simp [extend,overlay,single,e] at ha ⊢
    exact h _ _ ha

end Fresh.Effect.Branch.Regular.Nested.Args.Eval
