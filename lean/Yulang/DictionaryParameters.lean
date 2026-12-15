import Yulang.RecursiveExecution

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

/-- A nominal method argument has one position for the second role
input. The other positions refer to the associated value of this same
dictionary. They may occur on either side of the input. -/
structure Command where
  shell : Nat
  before : Nat
  after : Nat

def Command.pack (w : Command) (key answer : Roles.Term) : Roles.Term :=
  .app w.shell (List.replicate w.before answer ++ key :: List.replicate w.after answer)

def Command.key (w : Command) : Roles.Term → Option Roles.Term
  | .app head args =>
    if head = w.shell ∧ args.length = w.before + (w.after + 1) then args[w.before]? else none
  | .var _ => none

theorem Command.key_pack (w : Command) (k answer : Roles.Term) :
    w.key (w.pack k answer) = some k := by
  simp [key, pack]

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

def formals (g : Goal) : List Roles.Term :=
  match g.args, δ.command g.role with
  | [receiver, key], some w => [receiver, w.pack key (σ.output g)]
  | args, _ => args

def methodType (g : Goal) : CoreType n Key :=
  let result := (δ.arguments g.role).foldr (fun arg rest =>
    pureType (.arrow arg InfiniteRowHygiene.emptyRow rest.1 rest.2))
    (δ.meaning (σ.output g), σ.row g)
  ((formals δ σ g).foldr (fun arg rest => pureType (.arrow (δ.meaning arg)
    InfiniteRowHygiene.emptyRow rest.1 rest.2)) result).1

def assign (θ : Subst) : Slots α → CoreComp n Key
  | .inl goal => pureType (methodType δ σ (goal.subst θ))
  | .inr (.inl v) => pureType (δ.meaning (θ v))
  | .inr (.inr v) => σ.outer v

def extend (qs : List Goal) (Γ : List Layout) : List Layout :=
  qs.map (fun q => δ.layout q.role) ++ Γ

def context (qs : List Goal) (ctx : Ctx n Key (Nat ⊕ α)) : Ctx n Key (Slots α) :=
  qs.map (fun q => Scheme.mono (.pure (.var (.inl q)))) ++ ctx.rename Sum.inr

def liftProtocol (p : Protocol Key Atom α) : Protocol Key Atom (Slots α) :=
  p.rename (fun x => .inr (.inr x))

theorem protocol_eq (p : Protocol Key Atom α) (θ : Subst) :
    (liftProtocol p).eval (assign δ σ θ) = p.eval σ.outer := by
  unfold liftProtocol Protocol.eval Protocol.rename
  congr 1 <;> funext k <;> exact Inference.TyTerm.eval_rename (Model n Key) (assign δ σ θ)
    (fun x => .inr (.inr x)) _

abbrev Cache := (g : Goal) → Option (Result n Key Atom (δ.layout g.role).shape)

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

abbrev Entry (i : Impl) := Artifact n Key Atom (extend δ i.constraints []) (Slots α)
abbrev Catalog (α : Type) := (i : Impl) → Option (Entry (α := α) δ i)

/-- Only the method's own where parameters are in scope. Elaborate
each declaration once, before substituting any caller's goal. -/
def compile (i : Impl) : Option (Entry (α := α) δ i) := do
  let src ← (δ.body i).map ULift.up
  let out ← RecursiveExecution.infer δ.core (liftProtocol p)
    (extend δ i.constraints []) (context i.constraints []) src.down
  if out.layout = δ.layout i.role then some out else none

def prepare : List Impl → Option (Catalog δ α)
  | [] => some (fun _ => none)
  | i :: is => do
    let head ← compile δ p i
    let tail ← prepare is
    return fun j => if h : i = j then some (h ▸ head) else tail j

theorem prepared {is : List Impl} {cat : Catalog δ α} (ok : prepare δ p is = some cat)
    (i : Impl) (mem : i ∈ is) :
    ∃ src out, cat i = some out ∧ δ.body i = some src ∧
      RecursiveExecution.infer δ.core (liftProtocol p) (extend δ i.constraints [])
        (context i.constraints []) src = some out ∧ out.layout = δ.layout i.role := by
  induction is generalizing cat with
  | nil => cases mem
  | cons j js ih =>
    rw [prepare] at ok
    obtain ⟨entry, head, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    by_cases same : j = i
    · subst j
      unfold compile at head
      obtain ⟨src, decl, next⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨src, source, rfl⟩ := Option.map_eq_some_iff.mp decl
      obtain ⟨out, checked, result⟩ := Option.bind_eq_some_iff.mp next
      split at result
      · cases Option.some.inj result
        exact ⟨src, entry, by simp, source, checked, by assumption⟩
      · contradiction
    · simp only [dite_eq_right same]
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

end Yulang.UnifiedInference.DictionaryParameters
