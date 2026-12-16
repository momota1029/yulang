import Yulang.MemberDeclarations

/-! A qualified program has ordinary, hidden method parameters. Their
layouts are fixed at definition time. Their types, including latent rows,
are shared with the instantiated goals at the call site. Child slots
belong to their own impl, not to the client's lexical environment. -/
namespace Yulang.UnifiedInference.DictionaryParameters

open Roles (Goal Impl Subst)
open OperationalTyping (Env)
open FieldInference (Layout shapes)
open RecursiveExecution (Ctx Program Artifact pureType)
open OperationPackets (Protocol)
open PartialEvaluation (Result Good)
open InfiniteOperationalCorrespondence (CoreType CoreComp Model)
open RecursiveEffects (Scheme)

variable {n : Nat} {Key Atom α : Type}

/-- The two namespaces on the left are local to a single definition.
The rightmost slots belong to the surrounding computation. -/
abbrev Slots (α : Type) := Goal ⊕ Nat ⊕ α

structure Decls (n : Nat) (Key Atom : Type) where
  core : RecursiveExecution.Decls n Key Atom
  library : Roles.AssocEnv
  decreasing : Roles.WellFormed library.cores
  layout : Nat → Layout
  meaning : Roles.Term → CoreType n Key
  effects : (i : Impl) → Subst →
    (Fin i.constraints.length → RecursiveRows.SetRow n Key) → RecursiveRows.SetRow n Key
  body : Impl → Option (Program n Key Atom)
  /-- Ordinary curried inputs after the dictionary keys. A callback's
  latent row belongs to its arrow, not to the lookup or the receiver. -/
  arguments : Nat → List (CoreType n Key) := fun _ => []
  command : Nat → Option Command := fun _ => none
  /-- A multi-method declaration replaces the single closure with an
  ordered record. Its owner is a resolved, internal record identity. -/
  bundle : Nat → Option (Bundle n Key) := fun _ => none
  members : Impl → List (Nat × FieldInference.Term n Key Atom) := fun _ => []

structure Assignment (n : Nat) (Key α : Type) where
  outer : α → CoreComp n Key
  nominal : Subst
  visible : Impl → Bool
  output : Goal → Roles.Term
  row : Goal → RecursiveRows.SetRow n Key

variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

def ValidDecls : Prop :=
  CompanionInference.ValidDecls δ.core ∧
  Roles.AssocWellFormed δ.library δ.core.roles.roles

def scope : Roles.AssocEnv where
  impls := δ.library.impls.filter (fun i => σ.visible i.impl)
  coherent := fun i hi j hj => δ.library.coherent i (List.mem_filter.mp hi).1
    j (List.mem_filter.mp hj).1

theorem available {i : Impl} (h : i ∈ (scope δ σ).cores) : i ∈ δ.library.cores := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨d, (List.mem_filter.mp hd).1, rfl⟩

theorem decreasing : Roles.WellFormed (scope δ σ).cores :=
  fun _ h => δ.decreasing _ (available δ σ h)

theorem scope_valid (valid : ValidDecls δ) : Roles.AssocWellFormed (scope δ σ) δ.core.roles.roles :=
  fun i h => valid.2 i (List.mem_filter.mp h).1

def layoutOf (role : Nat) :=
  match δ.bundle role with
  | none => δ.layout role
  | some b => b.layout

def bodyOf (i : Impl) : Option (Program n Key Atom) :=
  match δ.bundle i.role with
  | none => δ.body i
  | some b => b.assemble δ.core (δ.members i)

def methodType (g : Goal) : CoreType n Key :=
  match δ.bundle g.role with
  | none => arrowType δ.meaning g (σ.output g) (σ.row g)
      (δ.command g.role) (δ.arguments g.role)
  | some b => b.typeOf δ.meaning g (σ.output g) (σ.row g)

theorem single_of_arrow (role : Nat) (a b : OperationalTyping.Shape)
    (h : (layoutOf δ role).shape = .arrow a b) : δ.bundle role = none := by
  unfold layoutOf at h
  split at h
  · assumption
  · contradiction

def assign (θ : Subst) : Slots α → CoreComp n Key
  | .inl goal => pureType (methodType δ σ (goal.subst θ))
  | .inr (.inl v) => pureType (δ.meaning (θ v))
  | .inr (.inr v) => σ.outer v

def extend (qs : List Goal) (Γ : List Layout) : List Layout :=
  qs.map (fun q => layoutOf δ q.role) ++ Γ

def context (qs : List Goal) (ctx : Ctx n Key (Nat ⊕ α)) : Ctx n Key (Slots α) :=
  qs.map (fun q => Scheme.mono (.pure (.var (.inl q)))) ++ ctx.rename Sum.inr

def liftProtocol (p : Protocol Key Atom α) : Protocol Key Atom (Slots α) :=
  p.rename (fun x => .inr (.inr x))

theorem protocol_eq (p : Protocol Key Atom α) (θ : Subst) :
    (liftProtocol p).eval (assign δ σ θ) = p.eval σ.outer := by
  unfold liftProtocol Protocol.eval Protocol.rename
  congr 1 <;> funext k <;> exact Inference.TyTerm.eval_rename (Model n Key) (assign δ σ θ)
    (fun x => .inr (.inr x)) _

abbrev Cache := (g : Goal) → Option (Result n Key Atom (layoutOf δ g.role).shape)

def supply {Γ : List Layout} (cache : Cache δ) (θ : Subst)
    (env : Env (Result n Key Atom) (shapes Γ)) :
    (qs : List Goal) → Option (Env (Result n Key Atom) (shapes (extend δ qs Γ)))
  | [] => some env
  | q :: rest => do
    let head ← cache (q.subst θ)
    let tail ← supply cache θ env rest
    return Env.cons head tail

abbrev Ready (p : Protocol Key Atom α) (cache : Cache δ) (g : Goal) :=
  ∃ v, cache g = some v ∧ Good (p.eval σ.outer) (pureType (methodType δ σ g)) v

theorem supply_valid (p : Protocol Key Atom α) (cache : Cache δ) (θ : Subst)
    {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)}
    {env : Env (Result n Key Atom) (shapes Γ)}
    (inputs : RecursiveExecution.EnvRel (p.eval σ.outer) ctx (assign δ σ θ ∘ Sum.inr) env)
    (qs : List Goal) (available : ∀ q ∈ qs, Ready δ σ p cache (q.subst θ)) :
    ∃ actual, supply δ cache θ env qs = some actual ∧
      RecursiveExecution.EnvRel ((liftProtocol p).eval (assign δ σ θ))
        (context qs ctx) (assign δ σ θ) actual := by
  rw [protocol_eq]
  induction qs with
  | nil =>
    obtain ⟨bs, rel, ok⟩ := inputs
    exact ⟨env, rfl, bs, rel.rename Sum.inr _ rfl, ok⟩
  | cons q rest ih =>
    obtain ⟨v, found, valid⟩ := available q (by simp)
    obtain ⟨tail, supplied, bs, rel, ok⟩ := ih fun r h => available r (.tail _ h)
    refine ⟨Env.cons v tail, ?_, _, rel.mono (.pure (.var (.inl q))), ok.mono _ v valid⟩
    simp [supply, found, supplied]
    rfl

variable (p : Protocol Key Atom α) [DecidableEq Key]

/-- Helpers introduced by lowering sit behind the where parameters.
They must be valid for every substitution of the method's type variables,
including substitutions unrelated to the client's nominal arguments. -/
structure MethodFrame (n : Nat) (p : Protocol Key Atom α) where
  layouts : List Layout
  ctx : Ctx n Key (Nat ⊕ α)
  env : Env (Result n Key Atom) (shapes layouts)
  convert : Nat → RecursiveExecution.Stage n Key Atom
  valid : ∀ ρ η, η ∘ Sum.inr = ρ → RecursiveExecution.EnvRel (p.eval ρ) ctx η env

def bare {p : Protocol Key Atom α} : MethodFrame n p where
  layouts := []
  ctx := []
  env := Env.nil
  convert _ := RecursiveExecution.unchanged
  valid _ _ _ := ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, by intro s v; cases v⟩

/-- Store only the closed support environment, never the caller's
dictionaries. At instantiation the linker supplies the latter afresh. -/
structure Entry (i : Impl) (α : Type) where
  layouts : List Layout
  env : Env (Result n Key Atom) (shapes layouts)
  body : Artifact n Key Atom (extend δ i.constraints layouts) (Slots α)

abbrev Catalog (α : Type) := (i : Impl) → Option (Entry δ i α)

def compileUsing (frame : MethodFrame n p) (i : Impl) : Option (Entry δ i α) := do
  let src ← (bodyOf δ i).map ULift.up
  let out ← RecursiveExecution.inferUsing (frame.convert i.constraints.length) 0 δ.core
    (liftProtocol p) (extend δ i.constraints frame.layouts) (context i.constraints frame.ctx) src.down
  if out.layout = layoutOf δ i.role then some ⟨frame.layouts, frame.env, out⟩ else none

def prepareUsing (frame : MethodFrame n p) : List Impl → Option (Catalog δ α)
  | [] => some (fun _ => none)
  | i :: is => do
    let head ← compileUsing δ p frame i
    let tail ← prepareUsing frame is
    return fun j => if h : i = j then some (h ▸ head) else tail j

abbrev compile := compileUsing δ p bare
abbrev prepare := prepareUsing δ p bare

theorem preparedUsing (frame : MethodFrame n p) {is : List Impl} {cat : Catalog δ α}
    (ok : prepareUsing δ p frame is = some cat) (i : Impl) (mem : i ∈ is) :
    ∃ src out, cat i = some ⟨frame.layouts, frame.env, out⟩ ∧ bodyOf δ i = some src ∧
      RecursiveExecution.inferUsing (frame.convert i.constraints.length) 0 δ.core
        (liftProtocol p) (extend δ i.constraints frame.layouts)
        (context i.constraints frame.ctx) src = some out ∧ out.layout = layoutOf δ i.role := by
  induction is generalizing cat with
  | nil => cases mem
  | cons j js ih =>
    rw [prepareUsing] at ok
    obtain ⟨entry, head, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    by_cases same : j = i
    · subst j
      unfold compileUsing at head
      obtain ⟨src, decl, next⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨src, source, rfl⟩ := Option.map_eq_some_iff.mp decl
      obtain ⟨out, checked, result⟩ := Option.bind_eq_some_iff.mp next
      split at result
      · cases Option.some.inj result
        exact ⟨src, out, by simp, source, checked, by assumption⟩
      · contradiction
    · simp only [dite_eq_right same]
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

theorem prepared {is : List Impl} {cat : Catalog δ α} (ok : prepare δ p is = some cat)
    (i : Impl) (mem : i ∈ is) :
    ∃ src out, cat i = some ⟨[], Env.nil, out⟩ ∧ bodyOf δ i = some src ∧
      RecursiveExecution.infer δ.core (liftProtocol p) (extend δ i.constraints [])
        (context i.constraints []) src = some out ∧ out.layout = layoutOf δ i.role :=
  preparedUsing δ p bare ok i mem

end Yulang.UnifiedInference.DictionaryParameters
