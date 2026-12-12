import Fresh.EffectFromRecord

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Build
variable {k : Nat}

/-- Expression syntax for scalar arguments and for a separately
    written leading record. Field names have already been resolved. -/
inductive Arguments where
  | ordinary (xs : Call Term)
  | explicit (row : Record) (rest : List Term) (direct : Bool := false)
  deriving Repr

def scalarArgs (Γ : Context k) : List Term → Build k (List (Ref k))
  | [] => Build.pure []
  | t :: ts =>
    Build.bind (t.generate Γ) fun a =>
    Build.bind (scalarArgs Γ ts) fun as => Build.pure (a :: as)

def label {A : Type} (name : Option Nat) (a : A) : Arg A :=
  match name with
  | none => .pos a
  | some x => .named x a

def key {A : Type} : Arg A → Option Nat
  | .pos _ => none
  | .named x _ => some x

def cArgs (Γ : Context k) : List (Arg Term) → Build k (List (Arg (Ref k)))
  | [] => Build.pure []
  | t :: ts =>
    Build.bind (t.value.generate Γ) fun a =>
    Build.bind (cArgs Γ ts) fun as => Build.pure (label (key t) a :: as)

def Each {A B : Type} (r : A → B → Prop) : List A → List B → Prop
  | [], [] => True
  | x :: xs, y :: ys => r x y ∧ Each r xs ys
  | _, _ => False

theorem scalar_exact (xs : List Term) (le : Order k) (Γ ys) :
    Yields le (scalarArgs Γ xs) ys ↔ Each (Term.Types le Γ) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Each,scalarArgs,pure_iff]
  | cons x xs ih =>
    cases ys <;> simp [Each,scalarArgs,bind_iff,pure_iff,Term.exact,ih]

def ArgType (le : Order k) (Γ : Context k) (t : Arg Term) (a : Arg (Ref k)) :=
  key t = key a ∧ Term.Types le Γ t.value a.value

theorem c_exact (xs : List (Arg Term)) (le : Order k) (Γ ys) :
    Yields le (cArgs Γ xs) ys ↔ Each (ArgType le Γ) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Each,cArgs,pure_iff]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Each,cArgs,bind_iff,pure_iff]
    | cons y ys =>
      cases x <;> cases y <;>
        simp [Each,cArgs,bind_iff,pure_iff,Term.exact,ih,ArgType,key,label,Arg.value,eq_comm]
      rename_i l a r b
      by_cases h : l = r <;> simp [h]

structure Actual (k : Nat) where
  call : Call (Ref k)
  view : Ref k → View (Ref k)

def ordinary (call : Call (Ref k)) : Actual k := ⟨call,fun _ => .other⟩

def written (token : Ref k) (d : Shape (Ref k)) (xs : List (Ref k)) (direct : Bool) : Actual k :=
  ⟨if direct then .direct (token :: xs) else .c ((token :: xs).map Arg.pos),
   fun i => if i = token then .record d else .other⟩

namespace Arguments

def generate (Γ : Context k) (Δ : Records k) (token : Ref k) : Arguments → Build k (Actual k)
  | .ordinary (.c xs) => Build.bind (cArgs Γ xs) fun ys => Build.pure (Source.ordinary (.c ys))
  | .ordinary (.direct xs) =>
    Build.bind (scalarArgs Γ xs) fun ys => Build.pure (Source.ordinary (.direct ys))
  | .explicit r xs direct =>
    Build.bind (r.generate Γ Δ) fun d =>
    Build.bind (scalarArgs Γ xs) fun ys => Build.pure (written token d ys direct)

def Types (le : Order k) (Γ : Context k) (Δ : Records k) (token : Ref k) :
    Arguments → Actual k → Prop
  | .ordinary (.c xs), c =>
    ∃ ys, Each (ArgType le Γ) xs ys ∧ c = Source.ordinary (.c ys)
  | .ordinary (.direct xs), c =>
    ∃ ys, Each (Term.Types le Γ) xs ys ∧ c = Source.ordinary (.direct ys)
  | .explicit r xs direct, c =>
    ∃ d, r.Types le Γ Δ d ∧ ∃ ys, Each (Term.Types le Γ) xs ys ∧ c = written token d ys direct

theorem exact (xs : Arguments) (le : Order k) (Γ Δ token c) :
    Yields le (xs.generate Γ Δ token) c ↔ xs.Types le Γ Δ token c := by
  match xs with
  | .ordinary (.c _) => simp only [generate,Types,bind_iff,pure_iff,c_exact]
  | .ordinary (.direct _) => simp only [generate,Types,bind_iff,pure_iff,scalar_exact]
  | .explicit .. => simp only [generate,Types,bind_iff,pure_iff,Record.exact,scalar_exact]

end Arguments
end Fresh.Effect.Branch.Regular.Nested.Args.Source
