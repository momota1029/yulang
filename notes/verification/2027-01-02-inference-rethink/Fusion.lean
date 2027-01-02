import Std

/- A model of pure product schemes with two formals. No source elaboration,
   effect constraints, or assumption about the availability of printed types. -/
namespace Fusion

inductive Term where
  | var (i : Bool)
  | pair (children : Bool → Term)
  | call (body : Term) (args : Bool → Term)

inductive Tree (A : Type) where
  | leaf (a : A)
  | fork (children : Bool → Tree A)

variable {A Q : Type}

def eval : Term → (Bool → Tree A) → Tree A
  | .var i, env => env i
  | .pair ts, env => .fork fun i => eval (ts i) env
  | .call f args, env => eval f (fun i => eval (args i) env)

structure Observer (A Q : Type) where
  leaf : Q → A → Prop
  allowed : Q → Prop
  child : Q → Bool → Q → Prop

def accepts (o : Observer A Q) : Tree A → Q → Prop
  | .leaf a, q => o.leaf q a
  | .fork ts, q =>
    o.allowed q ∧ ∀ i r, o.child q i r → accepts o (ts i) r

structure Table (Q : Type) where
  allowed : Q → Prop
  need : Q → Bool → Q → Prop

def Table.holds (t : Table Q) (q : Q) (p : Bool → Q → Prop) :=
  t.allowed q ∧ ∀ i r, t.need q i r → p i r

def compose (outer : Table Q) (inner : Bool → Table Q) : Table Q where
  allowed q := outer.holds q (fun i r => (inner i).allowed r)
  need q j s := ∃ i r, outer.need q i r ∧ (inner i).need r j s

theorem substitute (t : Table Q) (u : Bool → Table Q) (q : Q) (p : Bool → Q → Prop) :
    (compose t u).holds q p ↔ t.holds q (fun i r => (u i).holds r p) := by
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨a, fun i r h => ⟨b i r h, fun j s g => c j s ⟨i, r, h, g⟩⟩⟩
  · rintro ⟨a, b⟩
    refine ⟨⟨a, fun i r h => (b i r h).1⟩, ?_⟩
    rintro j s ⟨i, r, h, g⟩
    exact (b i r h).2 j s g

def compile (o : Observer A Q) : Term → Table Q
  | .var i => ⟨fun _ => True, fun q j r => i = j ∧ q = r⟩
  | .pair ts => compose ⟨o.allowed, o.child⟩ (fun i => compile o (ts i))
  | .call f args => compose (compile o f) (fun i => compile o (args i))

theorem inverse (o : Observer A Q) (f : Term) (env : Bool → Tree A) (q : Q) :
    (compile o f).holds q (fun i => accepts o (env i)) ↔ accepts o (eval f env) q := by
  induction f generalizing env q with
  | var i => simp [compile, Table.holds, eval]
  | pair ts ih =>
    rw [compile, substitute, eval, accepts]
    simp only [ih]
    rfl
  | call f args hf ha =>
    rw [compile, substitute, eval, ← hf]
    simp only [ha]

inductive Path where
  | step (side : Bool)
  | append (p s : Path)

def run : Path → Tree A → Option (Tree A)
  | .step _, .leaf _ => none
  | .step i, .fork ts => some (ts i)
  | .append p s, t => (run p t).bind (run s)

-- A miss means no shortcut. It never means a type error.
def cut : Term → Path → Option Bool
  | .pair ts, .step i =>
    match ts i with
    | .var j => some j
    | _ => none
  | .call f args, .append p s => (cut f p).bind (fun i => cut (args i) s)
  | _, _ => none

theorem fusion (g : Path) (f : Term) (j : Bool) (hit : cut f g = some j)
    (env : Bool → Tree A) : run g (eval f env) = some (env j) := by
  induction g generalizing f j env with
  | step i =>
    cases f with
    | pair ts =>
      simp only [cut] at hit
      split at hit <;> simp_all [eval, run]
    | _ => simp [cut] at hit
  | append p s hp hs =>
    cases f with
    | call body args =>
      simp only [cut, Option.bind_eq_some_iff] at hit
      obtain ⟨i, h, k⟩ := hit
      rw [eval, run, hp body i h]
      exact hs (args i) j k env
    | _ => simp [cut] at hit

#print axioms substitute
#print axioms inverse
#print axioms fusion

end Fusion
