import Yulang.RecursiveExecution

/-! Increasing the unfolding depth can only fill a cut. Function
results are compared on related arguments, including resumptions. -/
namespace Yulang.UnifiedInference.RecursiveExecution

open Directed OperationalTyping
open PartialEvaluation (Trace Result Val thenDo done stop continueWith)

variable {n : Nat} {Key Atom A B : Type} {Γ : List Shape} {a b s : Shape}

inductive Extends (p : A → A → Prop) : Trace n Key Atom A → Trace n Key Atom A → Prop
  | cut {x : Trace n Key Atom A} : Extends p stop x
  | value {x y : A} : p x y → Extends p (done x) (done y)
  | request {m : Occurrence n Key} {v : Atom} {f g : Atom → Trace n Key Atom A} :
      (∀ z, Extends p (f z) (g z)) →
      Extends p (.request m v f) (.request m v g)

variable {p : A → A → Prop} {q : B → B → Prop} {x y : Trace n Key Atom A}

theorem Extends.bind (h : Extends p x y) (f g : A → Trace n Key Atom B)
    (step : ∀ u v, p u v → Extends q (f u) (g v)) :
    Extends q (thenDo x f) (thenDo y g) := by
  induction h with
  | cut => exact .cut
  | value hv => exact step _ _ hv
  | request _ ih => exact .request ih

theorem Extends.shift (h : Extends p x y) (f : Occurrence n Key → Occurrence n Key) :
    Extends p (x.mapRequests f) (y.mapRequests f) := by
  induction h with
  | cut => exact .cut
  | value hv => exact .value hv
  | request _ ih => exact .request ih

theorem Extends.handle [DecidableEq Key] (h : Extends p x y) (keys : List Key)
    (ret ret' : A → Trace n Key Atom B)
    (arm arm' : Occurrence n Key → Atom → (Atom → Trace n Key Atom A) → Trace n Key Atom B)
    (returns : ∀ u v, p u v → Extends q (ret u) (ret' v))
    (ops : ∀ m v f g, (∀ z, Extends p (f z) (g z)) → Extends q (arm m v f) (arm' m v g)) :
    Extends q (Computation.shallowHandle keys (continueWith ret) arm x)
      (Computation.shallowHandle keys (continueWith ret') arm' y) := by
  induction h with
  | cut => exact .cut
  | value hv => exact returns _ _ hv
  | @request m v f g resumes ih =>
    simp only [Computation.shallowHandle]
    split
    · exact ops m v f g resumes
    · exact .request ih

def ExtVal : (s : Shape) → Val n Key Atom s → Val n Key Atom s → Prop
  | .atom, x, y => x = y
  | .pair a b, x, y => ExtVal a x.1 y.1 ∧ ExtVal b x.2 y.2
  | .arrow a b, f, g =>
    ∀ x y, Extends (ExtVal a) x y → Extends (ExtVal b) (f x) (g y)

def ExtEnv (x y : Env (Result n Key Atom) Γ) : Prop :=
  ∀ {s} (i : OperationalTyping.Var Γ s), Extends (ExtVal s) (x i) (y i)

variable {left right : Env (Result n Key Atom) Γ}

theorem ExtEnv.cons (h : ExtEnv left right) {x y : Result n Key Atom s}
    (first : Extends (ExtVal s) x y) : ExtEnv (Env.cons x left) (Env.cons y right) := by
  intro _ i
  cases i with
  | here => exact first
  | there i => exact h i

variable [DecidableEq Key]

theorem run_extends (e : Expr n Key Atom Γ s) (h : ExtEnv left right) :
    Extends (ExtVal s) (PartialEvaluation.run left e) (PartialEvaluation.run right e) := by
  induction e <;> simp only [PartialEvaluation.run]
  case var i => exact h i
  case lit => exact .value rfl
  case lam ih =>
    apply Extends.value
    intro x y e
    exact ih (h.cons e)
  case app ihf ihx =>
    exact (ihf h).bind _ _ (fun _ _ f => f _ _ (ihx h))
  case pair ihx ihy =>
    apply (ihx h).bind
    intro _ _ hl
    exact (ihy h).bind _ _ (fun _ _ hr => .value ⟨hl, hr⟩)
  case fst ih => exact (ih h).bind _ _ (fun _ _ hv => .value hv.1)
  case snd ih => exact (ih h).bind _ _ (fun _ _ hv => .value hv.2)
  case letE ihx ihb =>
    exact (ihx h).bind _ _ (fun _ _ hv => ihb (h.cons (.value hv)))
  case request ih =>
    apply (ih h).bind
    intro u v hv
    change u = v at hv
    subst v
    exact .request fun _ => .value rfl
  case boundary ih => exact (ih h).shift _
  case handler iha ihr iho =>
    apply (iha h).handle
    · exact fun _ _ hv => ihr (h.cons (.value hv))
    · intro _ _ f g pointwise
      apply iho
      refine ExtEnv.cons (s := .atom) ?_ (.value rfl)
      refine ExtEnv.cons h ?_
      apply Extends.value
      intro x y hxy
      apply hxy.bind
      intro u v hv
      change u = v at hv
      subst v
      exact pointwise u
  case widen ih => exact ih h

theorem unroll_extends (rhs : Expr n Key Atom (a :: Γ) a) {k j : Nat}
    (le : k ≤ j) (h : ExtEnv left right) :
    Extends (ExtVal a) (unroll left rhs k) (unroll right rhs j) := by
  induction k generalizing j with
  | zero => exact .cut
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j => exact run_extends rhs (h.cons (ih (Nat.le_of_succ_le_succ le)))

theorem run_mono (e : Code n Key Atom Γ s) {k j : Nat} (le : k ≤ j)
    (h : ExtEnv left right) : Extends (ExtVal s) (run k left e) (run j right e) := by
  induction e with
  | finish e => exact run_extends e h
  | group rhs tail ih =>
    exact (unroll_extends rhs le h).bind _ _ (fun _ _ hv => ih (h.cons (.value hv)))

theorem closed_mono (e : Code n Key Atom [] s) {k j : Nat} (le : k ≤ j) :
    Extends (ExtVal s) (run k Env.nil e) (run j Env.nil e) :=
  run_mono e le (fun i => nomatch i)


/-- A finite path supplies answers only for requests actually observed.
Neither an early return nor a cut consumes the remaining answers. -/
def follow : List Atom → Trace n Key Atom A → Trace n Key Atom A
  | [], t => t
  | _ :: _, .pure x => .pure x
  | v :: vs, .request _ _ k => follow vs (k v)

omit [DecidableEq Key] in
theorem Extends.follow (answers : List Atom) (h : Extends p x y) :
    Extends p (RecursiveExecution.follow answers x) (RecursiveExecution.follow answers y) := by
  induction answers generalizing x y with
  | nil => exact h
  | cons z zs ih =>
    cases h with
    | cut => exact .cut
    | value hv => exact .value hv
    | request hs => exact ih (hs z)

/-- At every position along every response path, a request once
observed has exactly the same signed mark and payload at all later
unfoldings. The continuation must extend at every response. -/
theorem request_stable (e : Code n Key Atom [] s) (answers : List Atom)
    {k j : Nat} (le : k ≤ j) {m v f}
    (seen : follow answers (run k Env.nil e) = .request m v f) :
    ∃ g, follow answers (run j Env.nil e) = .request m v g ∧
      ∀ z, Extends (ExtVal s) (f z) (g z) := by
  have more := (closed_mono e le).follow answers
  rw [seen] at more
  generalize follow answers (run j Env.nil e) = next at *
  cases more with
  | request hs => exact ⟨_, rfl, hs⟩

theorem return_stable (e : Code n Key Atom [] s) (answers : List Atom)
    {k j : Nat} (le : k ≤ j) {v}
    (seen : follow answers (run k Env.nil e) = done v) :
    ∃ w, follow answers (run j Env.nil e) = done w ∧ ExtVal s v w := by
  have more := (closed_mono e le).follow answers
  rw [seen] at more
  generalize follow answers (run j Env.nil e) = next at *
  cases more with
  | value hv => exact ⟨_, rfl, hv⟩

open InfiniteOperationalCorrespondence (CoreComp)
open FieldInference (Layout shapes)
open CompanionInference (ValidDecls)

open OperationPackets (Interface Protocol Fits)

def Admissible (σ : Interface n Key Atom) : List Atom → Trace n Key Atom A → Prop
  | [], _ => True
  | _ :: _, .pure _ => True
  | v :: vs, .request m _ k =>
    Fits (σ.output m.key) (σ.describe v) ∧ Admissible σ vs (k v)

omit [DecidableEq Key] in
theorem valid_follow {σ : Interface n Key Atom} (answers : List Atom) {c : CoreComp n Key}
    {t : Result n Key Atom s} (h : PartialEvaluation.Good σ c t)
    (ok : Admissible σ answers t) :
    PartialEvaluation.Good σ c (follow answers t) := by
  induction answers generalizing t with
  | nil => exact h
  | cons z zs ih =>
    cases t with
    | pure => exact h
    | request => exact ih (h.2.2 z ok.1) ok.2

/-- An unbounded observation is a node reached after finitely many
answers at some finite unfolding. Each response may need a different
unfolding; no uniform bound over response branches is imposed. -/
def Observed (σ : Interface n Key Atom) (trace : Nat → Result n Key Atom s) (answers : List Atom)
    (t : Result n Key Atom s) : Prop := ∃ k, Admissible σ answers (trace k) ∧ follow answers (trace k) = t

theorem observed_sound (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout) (ctx : Ctx n Key α)
    (src : Program n Key Atom) (out : Artifact n Key Atom Γ α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (decls : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel (p.eval ρ) ctx ρ env) :
    (∀ answers t, Observed (p.eval ρ) (fun k => run k env out.code) answers t → Prefix (p.eval ρ) c depth t) ∧
      LinkedDecls δ := by
  refine ⟨?_, (sound δ p Γ ctx src out ρ c env depth decls ok typed inputs).2⟩
  rintro answers _ ⟨k, okAnswers, rfl⟩
  exact prefix_of_valid c depth _ (valid_follow answers (valid δ p src Γ ctx out ρ c env k ok typed inputs) okAnswers)

end Yulang.UnifiedInference.RecursiveExecution
