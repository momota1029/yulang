import Fresh.Companion

namespace Fresh.Flow
open Companion Qualified

/-- Unary functions may refer to earlier functions. Variable 0 denotes the
    current parameter or the innermost value binding. -/
inductive Term : Nat → Type where
  | var : Term n
  | construct (o : Owner) (value : Term n) : Term n
  | record (k : String) (value : Term n) : Term n
  | bind (value body : Term n) : Term n
  | call (i : Fin n) (arg : Term n) : Term n
  | define (fn : Term n) (body : Term (n+1)) : Term n

inductive Tree (α : Type) where
  | leaf (a : α)
  | nominal (o : Owner) (v : Tree α)
  | field (k : String) (v : Tree α)

abbrev Result := Tree Unit

def plug (x : Tree α) : Result → Tree α
  | .leaf _ => x
  | .nominal o v => .nominal o (plug x v)
  | .field k v => .field k (plug x v)

/-- Compute the result scheme once at a definition, then substitute at calls. -/
def synthesize (env : Fin n → Result) (x : Result) : Term n → Result
  | .var => x
  | .construct o v => .nominal o (synthesize env x v)
  | .record k v => .field k (synthesize env x v)
  | .bind v b => synthesize env (synthesize env x v) b
  | .call i a => plug (synthesize env x a) (env i)
  | .define f b =>
    let scheme := synthesize env (.leaf ()) f
    synthesize (Fin.cases scheme env) x b

/-- Reference semantics on type trees. Closures re-evaluate the body at each call. -/
def evaluate (env : Fin n → Tree α → Tree α) (x : Tree α) : Term n → Tree α
  | .var => x
  | .construct o v => .nominal o (evaluate env x v)
  | .record k v => .field k (evaluate env x v)
  | .bind v b => evaluate env (evaluate env x v) b
  | .call i a => env i (evaluate env x a)
  | .define f b => evaluate (Fin.cases (fun y => evaluate env y f) env) x b

private theorem plug_comp (a b : Result) (x : Tree α) :
    plug x (plug b a) = plug (plug x b) a := by
  induction a <;> simp_all [plug]

theorem subst_exact (e : Term n) (env : Fin n → Result) (fs : Fin n → Tree α → Tree α)
    (agree : ∀ i v, plug v (env i) = fs i v) (s : Result) (x : Tree α) :
    plug x (synthesize env s e) = evaluate fs (plug x s) e := by
  induction e generalizing s x with
  | var => rfl
  | construct _ _ ih | record _ _ ih =>
    simp only [synthesize, evaluate, plug, ih env fs agree]
  | bind _ _ ih ib => simp only [synthesize, evaluate, ib env fs agree, ih env fs agree]
  | call i a ih => rw [synthesize, plug_comp, agree, ih env fs agree, evaluate]
  | define f b ih ib =>
    simp only [synthesize, evaluate]
    apply ib
    intro i v
    cases i using Fin.cases with
    | zero => exact ih env fs agree (.leaf ()) v
    | succ j => exact agree j v

def result (e : Term 0) := synthesize Fin.elim0 (.leaf ()) e

theorem result_exact (e : Term 0) (x : Tree α) :
    plug x (result e) = evaluate Fin.elim0 x e :=
  subst_exact e Fin.elim0 Fin.elim0 (fun i => i.elim0) (.leaf ()) x

theorem plug_leaf_injective (x : α) : Function.Injective (plug (Tree.leaf x)) := by
  intro a
  induction a with
  | leaf => intro b; cases b <;> simp [plug]
  | nominal _ _ ih | field _ _ ih =>
    intro b; cases b <;> simp [plug] <;> exact fun h g => ⟨h, ih g⟩

theorem plug_any_injective : Function.Injective (plug (Tree.leaf Input.any)) :=
  plug_leaf_injective _

/-- Characterize the entire nominal payload independently of the algorithm. -/
theorem nominal_iff (e : Term 0) (o : Owner) (p : Result) :
    result e = .nominal o p ↔
      ∀ x : Input, evaluate Fin.elim0 (.leaf x) e = .nominal o (plug (.leaf x) p) := by
  constructor
  · intro h x; rw [← result_exact, h, plug]
  · intro h
    apply plug_any_injective
    rw [result_exact, h, plug]

end Fresh.Flow
