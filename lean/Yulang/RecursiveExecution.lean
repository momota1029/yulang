import Yulang.PartialEvaluation

/-! Recursive components of functions, represented by a single value
(a closure or a record of closures). Each recursive reference shares
one computation variable. Generalization happens outside the component. -/
namespace Yulang.UnifiedInference.RecursiveExecution

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding CoreBindingTyping
  rowView signatures)
open InfiniteRowHygiene (emptyRow)
open PartialEvaluation (Val Result Member Good Supplies thenDo done stop)
open Inference (Comp CompTerm extend fresh₀ fresh₁)
open RecursiveEffects (Scheme SchemeEnv Formula)
open FieldInference (Layout Term shapes)
open CompanionInference (ValidDecls)

variable {n : Nat} {Key Atom α : Type} {Γ : List Shape} {s a : Shape}

abbrev Ctx (n : Nat) (Key α : Type) := SchemeEnv Key (Fin n) α
abbrev Related (ctx : Ctx n Key α) (ρ : α → CoreComp n Key) (bs : List (CoreBinding n Key)) :=
  RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key) ρ ctx bs

def EnvRel (ctx : Ctx n Key α) (ρ : α → CoreComp n Key) (env : Env (Result n Key Atom) Γ) :=
  ∃ bs, Related ctx ρ bs ∧ Supplies bs env

variable [DecidableEq Key]

def inside (ctx : Ctx n Key α) : Ctx n Key (Option α) :=
  Scheme.mono (.pure (.var none)) :: ctx.lift

/-- The result variable of this formula is also the shared variable in
the recursive context. Closure formation itself must be pure. -/
def tie (body : Scheme Key (Fin n) (Option α)) : Scheme Key (Fin n) α :=
  specialize body (.pure (.var none))

def pureType (t : CoreType n Key) : CoreComp n Key := (t, emptyRow)

theorem tie_exact (body : Scheme Key (Fin n) (Option α)) (ρ : α → CoreComp n Key)
    (c : CoreComp n Key) :
    Instance (tie body) ρ c ↔
      Instance body (extend (m := Model n Key) ρ c) (pureType c.1) := by
  have rule := specialize_exact body (.pure (.var none)) (extend (m := Model n Key) ρ c)
  unfold Instance at rule ⊢
  exact rule

/-- Each consumer picks a fresh solution below its required type.
Outer slots are not part of that choice. -/
def expose (fixed : Scheme Key (Fin n) α) : Scheme Key (Fin n) α :=
  Projection.propagate (.existsSlot (.and (fixed.rename (Option.map some))
    (Formula.compLe (.pure fresh₁.ty) fresh₀)))

def combine (fixed client : Scheme Key (Fin n) α) : Scheme Key (Fin n) α :=
  Projection.propagate (.and ((Formula.existsSlot fixed).rename some) client)

theorem expose_exact (fixed : Scheme Key (Fin n) α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key) :
    Instance (expose fixed) ρ c ↔ ∃ x, Instance fixed ρ x ∧
      Comp.le (Model n Key) (pureType x.1) c := by
  unfold Instance expose
  erw [Projection.propagate_exact]
  simp only [Formula.Holds, Formula.holds_rename]
  apply exists_congr
  intro x
  have same : extend (m := Model n Key) (extend ρ c) x ∘ Option.map some = extend ρ x := by
    funext i
    cases i <;> rfl
  rw [same]
  rfl

theorem combine_exact (fixed client : Scheme Key (Fin n) α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key) :
    Instance (combine fixed client) ρ c ↔ (∃ x, Instance fixed ρ x) ∧ Instance client ρ c := by
  unfold Instance combine
  erw [Projection.propagate_exact]
  simp only [Formula.Holds, Formula.holds_rename]
  rfl

/-- Represent a nonempty family by a declarative signature. The fallback
is a proved instance, never an assumed type of the recursive binding.
The case split is proof-only and is not run by inference or execution. -/
theorem extend_group {ctx : Ctx n Key α} {ρ : α → CoreComp n Key}
    {env : Env (Result n Key Atom) Γ} {fixed : Scheme Key (Fin n) α}
    (inputs : EnvRel ctx ρ env) (existsOne : ∃ x, Instance fixed ρ x)
    (v : Val n Key Atom a)
    (all : ∀ x, Instance fixed ρ x → Member x.1 a v) :
    EnvRel (expose fixed :: ctx) ρ (Env.cons (s := a) (done v) env) := by
  classical
  obtain ⟨bs, rel, ok⟩ := inputs
  obtain ⟨x₀, first⟩ := existsOne
  let admits := fun t : CoreType n Key => ∃ x, Instance fixed ρ x ∧ x.1 = t
  let pick := fun i : Fin 1 → CoreType n Key =>
    pureType (if admits (i 0) then i 0 else x₀.1)
  have selected (i) : admits (pick i).1 := by
    simp only [pick, pureType]
    by_cases h : admits (i 0)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact ⟨x₀, first, rfl⟩
  refine ⟨.signature 1 pick :: bs, rel.cons ?_, ok.cons _ _ ?_⟩
  · intro c
    have rule := expose_exact fixed ρ c
    have lift : Formula.Holds (Model n Key) (rowView n Key) (extend ρ c) (expose fixed) ↔
        Instance (expose fixed) ρ c := by unfold Instance; rfl
    erw [lift, rule, RecursiveEffects.BindingTyping.signature_iff]
    constructor
    · rintro ⟨x, hx, le⟩
      refine ⟨fun _ => x.1, ?_⟩
      have hit : admits x.1 := ⟨x, hx, rfl⟩
      unfold pick
      simp only [hit, ↓reduceIte]
      exact le
    · rintro ⟨i, le⟩
      obtain ⟨x, hx, eq⟩ := selected i
      exact ⟨x, hx, eq.symm ▸ le⟩
  · intro c h
    obtain ⟨i, le⟩ := (RecursiveEffects.BindingTyping.signature_iff _ _ _ _ _ _).mp h
    obtain ⟨x, hx, eq⟩ := selected i
    exact PartialEvaluation.weaken le (PartialEvaluation.returned (pick i) v (eq ▸ all x hx))


/-- Only the recursive variable gets a smaller unfolding. In particular
a closure retains its own previous environment when a handler forwards
or resumes it. There is no counter shared by independent invocations. -/
def unroll (env : Env (Result n Key Atom) Γ) (rhs : Expr n Key Atom (a :: Γ) a) :
    Nat → Result n Key Atom a
  | 0 => stop
  | k+1 => PartialEvaluation.run (Env.cons (unroll env rhs k) env) rhs

inductive Program (n : Nat) (Key Atom : Type) where
  | finish (body : FieldInference.Program n Key Atom)
  | group (layout : Layout) (rhs : Term n Key Atom) (tail : Program n Key Atom)

def functions : Term n Key Atom → Bool
  | .lam .. => true
  | .pair l r => functions l && functions r
  | .record _ fields => functions fields
  | _ => false

inductive Code (n : Nat) (Key Atom : Type) : List Shape → Shape → Type where
  | finish {Γ : List Shape} {s : Shape} : Expr n Key Atom Γ s → Code n Key Atom Γ s
  | group {Γ : List Shape} {s a : Shape} : Expr n Key Atom (a :: Γ) a → Code n Key Atom (a :: Γ) s → Code n Key Atom Γ s

def run {Γ : List Shape} {s : Shape} (k : Nat) (env : Env (Result n Key Atom) Γ) :
    Code n Key Atom Γ s → Result n Key Atom s
  | .finish e => PartialEvaluation.run env e
  | .group rhs tail =>
    thenDo (unroll env rhs k) fun v => run k (Env.cons (done v) env) tail

structure Artifact (n : Nat) (Key Atom : Type) (Γ : List Layout) (α : Type) where
  layout : Layout
  code : Code n Key Atom (shapes Γ) layout.shape
  scheme : Scheme Key (Fin n) α

abbrev Decls := CompanionInference.Decls

def infer (δ : Decls n Key Atom) (Γ : List Layout) (ctx : Ctx n Key α) :
    Program n Key Atom → Option (Artifact n Key Atom Γ α)
  | .finish body => do
    let out ← CompanionInference.infer δ body Γ ctx
    return ⟨out.layout, .finish out.code, out.scheme⟩
  | .group l rhs tail => do
    let _ ← (if functions rhs then some PUnit.unit else none : Option PUnit.{2})
    let group ← CompanionInference.infer δ (.last rhs) (l :: Γ) (inside ctx)
    if eq : group.layout = l then
      let fixed := tie group.scheme
      let more ← infer δ (l :: Γ) (expose fixed :: ctx) tail
      let compiled : Expr n Key Atom (shapes (l :: Γ)) l.shape :=
        cast (congrArg (fun t : Layout => Expr n Key Atom (shapes (l :: Γ)) t.shape) eq) group.code
      return ⟨more.layout, .group compiled more.code, combine fixed more.scheme⟩
    else none

private theorem component {δ : Decls n Key Atom} {Γ : List Layout}
    {src : FieldInference.Program n Key Atom} {ctx : Ctx n Key α}
    {out : FieldInference.Artifact n Key Atom Γ α} {ρ : α → CoreComp n Key}
    {env : Env (Result n Key Atom) (shapes Γ)} {c : CoreComp n Key}
    (ok : CompanionInference.infer δ src Γ ctx = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    Good c (PartialEvaluation.run env out.code) := by
  unfold CompanionInference.infer at ok
  split at ok
  · obtain ⟨_, _, success⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨block, _, compiled, scheme⟩ := FieldInference.elaborated success
    obtain ⟨bs, rel, h⟩ := inputs
    rw [← compiled]
    rw [← scheme] at typed
    exact PartialEvaluation.block block ((infer_exact _ _ _ _ _ rel).mp typed) h
  · contradiction

theorem unroll_valid {δ : Decls n Key Atom} {Γ : List Layout} {l : Layout}
    {rhs : Term n Key Atom} {ctx : Ctx n Key α} {ρ : α → CoreComp n Key}
    {env : Env (Result n Key Atom) (shapes Γ)} {c : CoreComp n Key}
    {expr : Expr n Key Atom (shapes (l :: Γ)) l.shape}
    {scheme : Scheme Key (Fin n) (Option α)}
    (ok : CompanionInference.infer δ (.last rhs) (l :: Γ) (inside ctx) = some ⟨l, expr, scheme⟩)
    (typed : Instance (tie scheme) ρ c) (inputs : EnvRel ctx ρ env) (k : Nat) :
    Good (pureType c.1) (unroll env expr k) := by
  obtain ⟨bs, rel, h⟩ := inputs
  induction k with
  | zero => exact ⟨trivial, trivial⟩
  | succ k ih =>
    apply component ok ((tie_exact _ _ _).mp typed)
    exact ⟨_, (rel.lift c).mono (.pure (.var none)), h.mono _ _ ih⟩

theorem valid (δ : Decls n Key Atom) (src : Program n Key Atom) (Γ : List Layout)
    (ctx : Ctx n Key α) (out : Artifact n Key Atom Γ α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (k : Nat)
    (ok : infer δ Γ ctx src = some out) (typed : Instance out.scheme ρ c)
    (inputs : EnvRel ctx ρ env) : Good c (run k env out.code) := by
  induction src generalizing Γ ctx with
  | finish body =>
    rw [infer] at ok
    obtain ⟨part, success, eq⟩ := Option.bind_eq_some_iff.mp ok
    have same := Option.some.inj eq
    subst out
    exact component success typed inputs
  | group l rhs tail ih =>
    rw [infer] at ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨actual, expr, scheme⟩, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i same
      change actual = l at same
      subst actual
      obtain ⟨rest, compiled, eq⟩ := Option.bind_eq_some_iff.mp ok
      have same := Option.some.inj eq
      subst out
      obtain ⟨one, client⟩ := (combine_exact (tie scheme) rest.scheme ρ c).mp typed
      have all := fun x hx => unroll_valid (c := x) checked hx inputs k
      obtain ⟨t, ht⟩ := one
      obtain ⟨o, eq⟩ := InfiniteOperationalCorrespondence.empty_bound_is_pure _ (all t ht).1
      change Good c (thenDo (unroll env expr k) fun v => run k (Env.cons (done v) env) rest.code)
      rw [eq]
      cases o with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        apply ih _ _ _ _ compiled client
        apply extend_group inputs ⟨t, ht⟩
        intro x hx
        have value := all x hx
        rw [eq] at value
        exact value.2
    · contradiction


def Prefix (c : CoreComp n Key) : Nat → Result n Key Atom s → Prop
  | 0, _ => True
  | _+1, .pure none => True
  | _+1, .pure (some v) => Member c.1 s v
  | d+1, .request mark _ resume =>
      c.2 mark ∧ ∀ answer, Prefix c d (resume answer)

/-- No fixed budget is chosen by the checker. An arbitrary finite
observation is permitted at every unfolding of every recursive group. -/
def SafePrefix (c : CoreComp n Key) (depth : Nat) (trace : Nat → Result n Key Atom s) :=
  ∀ k, Prefix c depth (trace k)

omit [DecidableEq Key] in
theorem prefix_of_valid (c : CoreComp n Key) (depth : Nat)
    (trace : Result n Key Atom s) (h : Good c trace) : Prefix c depth trace := by
  induction depth generalizing trace with
  | zero => trivial
  | succ d ih =>
    cases trace with
    | pure v => cases v <;> exact h.2
    | request mark payload k =>
      exact ⟨h.1.1, fun v => ih (k v) ⟨h.1.2 v, h.2 v⟩⟩

open MethodInference (declarations Linked associated_layout dispatch_evidence answer expected)
open CompanionInference (roles)
open Roles RoleDictionaries

def LinkedDecls (δ : Decls n Key Atom) :=
  ∀ id h, (declarations (roles δ)).lookup id = some h →
    ∃ g ty, δ.roles.references id = some g ∧ Linked (roles δ) g h ∧
      answer (roles δ) g = some ty ∧ expected (roles δ) g ty = some h.layout ∧
      ∀ rhs, AssocDerives δ.roles.visible δ.roles.roles g (δ.roles.result g.role) rhs → rhs = ty

theorem sound (δ : Decls n Key Atom) (Γ : List Layout) (ctx : Ctx n Key α)
    (src : Program n Key Atom) (out : Artifact n Key Atom Γ α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (decls : ValidDecls δ) (ok : infer δ Γ ctx src = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (fun k => run k env out.code) ∧ LinkedDecls δ := by
  refine ⟨fun k => prefix_of_valid c depth _ (valid δ src Γ ctx out ρ c env k ok typed inputs), ?_⟩
  intro id h found
  obtain ⟨g, ref, hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ty, selected, signature, _, unique⟩ := associated_layout (roles δ) decls g h hit
  exact ⟨g, ty, ref, (dispatch_evidence (roles δ) g h hit).2, selected, signature, unique⟩

end Yulang.UnifiedInference.RecursiveExecution
