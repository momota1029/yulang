import Yulang.QualifiedExecution

/-! §1.5. Resolve a flat infix chain using a stack of pending right
operands. A number is the rank of a declared binding power among the
finitely many powers used by this program. Equal powers continue the
current operand, exactly as a non-strict precedence-climbing threshold. -/
namespace Yulang.UnifiedInference.QualifiedExecution.OperatorChains

open FieldInference (Term Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

structure Op (T : Type) where
  fn : T
  tight : Bool
  left : Nat
  right : Nat

abbrev Step (T : Type) := Op T × T

structure Frame (T : Type) where
  apply : T → T
  tight : Bool
  right : Nat

abbrev Stack (T : Type) := List (Frame T)
abbrev State (T : Type) := Stack T × T

variable {T : Type}

/-- An infix counts as tight only if both gaps are empty. -/
def weaker (incoming pending : Bool) (left right : Nat) :=
  if incoming == pending then decide (left < right) else pending

def drain (o : Op T) : Stack T → T → State T
  | [], v => ([], v)
  | f :: fs, v =>
    if weaker o.tight f.tight o.left f.right then drain o fs (f.apply v)
    else (f :: fs, v)

def finish : Stack T → T → T
  | [], v => v
  | f :: fs, v => finish fs (f.apply v)

variable (app : T → T → T)

def push (s : State T) (step : Step T) : State T :=
  let o := step.1
  let r := drain o s.1 s.2
  (⟨app (app o.fn r.2), o.tight, o.right⟩ :: r.1, step.2)

def parse (first : T) (steps : List (Step T)) : T :=
  let s := steps.foldl (push app) ([], first)
  finish s.1 s.2

def Tight (stack : Stack T) := ∀ f ∈ stack, f.tight = true

def Loose (stack : Stack T) := ∀ f ∈ stack.head?, f.tight = false

private def below (s : State T) (base : Stack T) : State T := (s.1 ++ base, s.2)

private theorem drain_tight (o : Op T) (inner base : Stack T) (v : T)
    (hi : o.tight = true) (lo : Loose base) :
    drain o (inner ++ base) v = below (drain o inner v) base := by
  induction inner generalizing v with
  | nil =>
    cases base with
    | nil => rfl
    | cons f fs =>
      have h : f.tight = false := lo f rfl
      simp [drain, weaker, hi, h, below]
  | cons f fs ih =>
    simp only [List.cons_append, drain]
    split
    · exact ih _
    · rfl

private theorem drain_keeps (o : Op T) (inner : Stack T) (v : T)
    (ok : Tight inner) : Tight (drain o inner v).1 := by
  induction inner generalizing v with
  | nil => exact ok
  | cons f fs ih =>
    rw [drain]
    split
    · exact ih _ (fun x hx => ok x (by simp [hx]))
    · exact ok

private theorem drain_loose (o : Op T) (inner base : Stack T) (v : T)
    (hi : Tight inner) (lo : o.tight = false) :
    drain o (inner ++ base) v = drain o base (finish inner v) := by
  induction inner generalizing v with
  | nil => rfl
  | cons f fs ih =>
    have h := hi f (by simp)
    simpa [finish,drain,weaker,h,lo] using ih (f.apply v) (fun x hx => hi x (by simp [hx]))

private theorem fold_tight (xs : List (Step T)) (s : State T) (base : Stack T)
    (ok : Tight s.1) (lo : Loose base) (hi : ∀ x ∈ xs, x.1.tight = true) :
    let r := xs.foldl (push app) s
    Tight r.1 ∧ xs.foldl (push app) (below s base) = below r base := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    have tight := hi x (by simp)
    have valid : Tight (push app s x).1 := by
      simpa [push, Tight, tight] using drain_keeps x.1 s.1 s.2 ok
    have eq : push app (below s base) x = below (push app s x) base := by
      simp [push, below, drain_tight _ _ _ _ tight lo]
    simp only [List.foldl_cons,eq]
    exact ih _ valid (fun y hy => hi y (by simp [hy]))

private theorem finish_append (inner base : Stack T) (v : T) :
    finish (inner ++ base) v = finish base (finish inner v) := by
  induction inner generalizing v <;> simp [finish, *]

def Boundary (tail : List (Step T)) := ∀ x ∈ tail.head?, x.1.tight = false

def run (s : State T) (xs : List (Step T)) : T :=
  let r := xs.foldl (push app) s
  finish r.1 r.2

/-- Compress a maximal tight segment before running any surrounding
operator. There is no hypothesis comparing numerical binding powers. -/
theorem compress (base : Stack T) (v : T) (xs tail : List (Step T))
    (lo : Loose base) (hi : ∀ x ∈ xs, x.1.tight = true) (stop : Boundary tail) :
    run app (base, v) (xs ++ tail) = run app (base, parse app v xs) tail := by
  obtain ⟨valid, eq⟩ := fold_tight app xs ([],v) base (by simp [Tight]) lo hi
  change xs.foldl (push app) (base,v) = _ at eq
  unfold run parse
  simp only [List.foldl_append,eq]
  cases tail with
  | nil => exact finish_append _ _ _
  | cons x more =>
    have loose := stop x rfl
    simp only [List.foldl_cons, push, below, drain_loose _ _ _ _ valid loose]

theorem tight_first (v : T) (xs tail : List (Step T))
    (hi : ∀ x ∈ xs, x.1.tight = true) (stop : Boundary tail) :
    parse app v (xs ++ tail) = parse app (parse app v xs) tail :=
  compress app [] v xs tail (by simp [Loose]) hi stop

theorem tight_block (first : T) (pre : List (Step T)) (o : Op T) (v : T)
    (xs tail : List (Step T)) (lo : o.tight = false)
    (hi : ∀ x ∈ xs, x.1.tight = true) (stop : Boundary tail) :
    parse app first (pre ++ (o,v) :: (xs ++ tail)) =
    parse app first (pre ++ (o,parse app v xs) :: tail) := by
  let r := pre.foldl (push app) ([],first)
  let base := (push app r (o,v)).1
  have loose : Loose base := by simp [Loose,base,push,lo]
  simpa only [parse, run, base, r, push, List.foldl_append, List.foldl_cons] using
    compress app base v xs tail loose hi stop

variable {n : Nat} {Key Atom α : Type}
  (first : Term n Key Atom) (steps : List (Step (Term n Key Atom)))
  [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)

def source : Source n Key Atom :=
  ⟨requires, .finish (.last (parse Term.app first steps))⟩

def infer : Option (Artifact δ Γ α) :=
  QualifiedExecution.infer δ p Γ ctx (source first steps requires)

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer first steps δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core :=
  QualifiedExecution.sound δ p Γ ctx (source first steps requires) out σ c env depth valid ok typed inputs

structure Unary (T : Type) where
  fn : T
  tight : Bool
  right : Nat

abbrev Operand (T : Type) := List (Unary T) × T

/-- Prefixes arrive outermost first. The innermost frame therefore
meets the next infix before any enclosing prefix or infix. -/
def enter (base : Stack T) (a : Operand T) : State T :=
  (a.1.foldl (fun fs u => ⟨app u.fn, u.tight, u.right⟩ :: fs) base, a.2)

def pushWith (s : State T) (step : Op T × Operand T) : State T :=
  enter app (push app s (step.1, step.2.2)).1 step.2

def parseWith (a : Operand T) (xs : List (Op T × Operand T)) : T :=
  let r := xs.foldl (pushWith app) (enter app [] a)
  finish r.1 r.2

theorem infix_only (v : T) (xs : List (Step T)) :
    parseWith app ([],v) (xs.map (fun x => (x.1,[],x.2))) = parse app v xs := by
  have aux (s : State T) :
      (xs.map (fun x => (x.1,[],x.2))).foldl (pushWith app) s = xs.foldl (push app) s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, ih]
      rfl
  simp [parseWith, parse, aux, enter]

theorem prefix_infix (u : Unary T) (a : T) (o : Op T) (b : T) :
    parseWith app ([u],a) [(o,[],b)] =
      if weaker o.tight u.tight o.left u.right then app (app o.fn (app u.fn a)) b
      else app u.fn (app (app o.fn a) b) := by
  simp [parseWith, pushWith, enter, push, drain]
  split <;> rfl

section
variable (a : Operand (Term n Key Atom)) (xs : List (Op (Term n Key Atom) × Operand (Term n Key Atom)))

def sourceWith (goals : List Roles.Goal) : Source n Key Atom :=
  ⟨goals, .finish (.last (parseWith Term.app a xs))⟩

def inferWith (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (goals : List Roles.Goal) :
    Option (Artifact δ Γ α) :=
  QualifiedExecution.infer δ p Γ ctx (sourceWith a xs goals)

theorem soundWith (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : inferWith a xs δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core :=
  QualifiedExecution.sound δ p Γ ctx (sourceWith a xs requires) out σ c env depth valid ok typed inputs
end

/-- Recursive descent specification for an infix operand with a lower
bound. The two recursive calls read the right operand and then continue
the enclosing loop on its unconsumed suffix. -/
abbrev Bound := Option (Bool × Nat)

def stops (b : Bound) (o : Op T) : Bool :=
  b.any fun p => weaker o.tight p.1 o.left p.2

inductive Climbs : Bound → T → List (Step T) → T → List (Step T) → Prop where
  | done : Climbs b v [] v []
  | stop : stops b o = true → Climbs b v ((o,a)::rest) v ((o,a)::rest)
  | next : stops b o = false →
      Climbs (some (o.tight,o.right)) a rest rhs more →
      Climbs b (app (app o.fn v) rhs) more result tail →
      Climbs b v ((o,a)::rest) result tail

theorem stopped {b : Bound} {v x : T} {xs ys : List (Step T)}
    (h : Climbs app b v xs x ys) : ∀ y ∈ ys.head?, stops b y.1 = true := by
  induction h <;> simp_all

def threshold (fs : Stack T) := fs.head?.map fun f => (f.tight,f.right)

theorem climb_run {b : Bound} {v x : T} {xs ys : List (Step T)}
    (h : Climbs app b v xs x ys) (fs : Stack T) (eq : threshold fs = b) :
    run app (fs,v) xs = run app (fs,x) ys := by
  induction h generalizing fs with
  | done | stop => rfl
  | @next b o a rest rhs more v result tail go child _ ih ih' =>
    have no : drain o fs v = (fs,v) := by
      subst b
      cases fs with
      | nil => rfl
      | cons f fs =>
        change weaker o.tight f.tight o.left f.right = false at go
        simp [drain,go]
    let f : Frame T := ⟨app (app o.fn v), o.tight, o.right⟩
    have shift : push app (fs,v) (o,a) = (f::fs,a) := by simp [push,no,f]
    have close : run app (f::fs,rhs) more = run app (fs,f.apply rhs) more := by
      cases more with
      | nil => rfl
      | cons y ys =>
        have isWeak : weaker y.1.tight f.tight y.1.left f.right = true :=
          stopped app child y rfl
        simp [run,push,drain,isWeak]
    change run app (push app (fs,v) (o,a)) rest = _
    rw [shift, ih _ rfl, close]
    exact ih' fs eq

theorem parse_eq {v x : T} {xs : List (Step T)}
    (h : Climbs app none v xs x []) : parse app v xs = x :=
  climb_run app h [] rfl

/-- Every call can finish or return the first weaker operator.
Even if its right operand immediately stops, the enclosing loop has
consumed at least one infix before continuing. -/
theorem climb_exists (b : Bound) (v : T) (xs : List (Step T)) :
    ∃ x ys, Climbs app b v xs x ys ∧ ys.length ≤ xs.length := by
  cases xs with
  | nil => exact ⟨v, [], .done, Nat.le_refl _⟩
  | cons step rest =>
    obtain ⟨o, a⟩ := step
    cases h : stops b o with
    | true => exact ⟨v, _, .stop h, Nat.le_refl _⟩
    | false =>
      obtain ⟨rhs, more, child, size⟩ := climb_exists (some (o.tight,o.right)) a rest
      obtain ⟨x, ys, next, bound⟩ := climb_exists b (app (app o.fn v) rhs) more
      exact ⟨x, ys, .next h child next, by simp; omega⟩
termination_by xs.length
decreasing_by all_goals simp_wf <;> omega

/-- Exact for every complete infix chain, without a derivation as input. -/
theorem parse_exact (v x : T) (xs : List (Step T)) :
    parse app v xs = x ↔ Climbs app none v xs x [] := by
  refine ⟨?_, parse_eq app⟩
  obtain ⟨result, rest, h, _⟩ := climb_exists app none v xs
  cases rest with
  | nil =>
    rw [parse_eq app h]
    rintro rfl
    exact h
  | cons y ys => exact Bool.noConfusion (stopped app h y rfl)

end Yulang.UnifiedInference.QualifiedExecution.OperatorChains
