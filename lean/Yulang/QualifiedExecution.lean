import Yulang.DictionaryLink

/-! §6. Infer a recursive client once with ordinary variables denoting
its where parameters. Instantiation takes a caller's assignment, never
an environment of trusted method closures. -/
namespace Yulang.UnifiedInference.QualifiedExecution

open DictionaryParameters
open FieldInference (Layout shapes)
open Roles (Goal)
open RecursiveExecution (Ctx)
open OperationPackets (Protocol)
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

structure Source (n : Nat) (Key Atom : Type) where
  requires : List Goal
  body : RecursiveExecution.Program n Key Atom

structure Scheme (n : Nat) (Key α : Type) where
  requires : List Goal
  methods : Schemes n Key α
  result : RecursiveEffects.Scheme Key (Fin n) (Slots α)

structure Artifact (δ : Decls n Key Atom) (Γ : List Layout) (α : Type) where
  requires : List Goal
  methods : Catalog δ α
  client : RecursiveExecution.Artifact n Key Atom (extend δ requires Γ) (Slots α)

variable (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout)
  (ctx : Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)

def scheme (out : Artifact δ Γ α) : Scheme n Key α :=
  ⟨out.requires, schemas δ out.methods, out.client.scheme⟩

def Instance (s : Scheme n Key α) (σ : Assignment n Key α) (c : CoreComp n Key) :=
  (∀ g, Reachable δ σ s.requires g → Clause δ σ s.methods g) ∧
  UnifiedInference.Instance s.result (assign δ σ σ.nominal) c

variable [DecidableEq Key]

def inferWith (frame : MethodFrame n p) (stage : RecursiveExecution.Stage n Key Atom) : Option (Artifact δ Γ α) := do
  let methods ← prepareUsing δ p frame δ.library.cores
  let client ← RecursiveExecution.inferUsing stage 0 δ.core (liftProtocol p) (extend δ src.requires Γ)
    (context src.requires ctx) src.body
  return ⟨src.requires, methods, client⟩

def inferUsing (stage : RecursiveExecution.Stage n Key Atom) : Option (Artifact δ Γ α) :=
  inferWith δ p Γ ctx src bare stage

def infer : Option (Artifact δ Γ α) :=
  inferUsing δ p Γ ctx src RecursiveExecution.unchanged

variable (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
  (env : Env (Result n Key Atom) (shapes Γ))

def run (k : Nat) : Option (Result n Key Atom out.client.layout.shape) := do
  let actual ← supply δ (instantiate δ σ out.requires out.methods k) σ.nominal env out.requires
  return RecursiveExecution.run k actual out.client.code

def EnvRel := RecursiveExecution.EnvRel (p.eval σ.outer) ctx
  (assign δ σ σ.nominal ∘ Sum.inr) env

/-- Failure to link is an outer none, rejected even at depth zero.
A cut in the recursive computation is a different, inner none. -/
def SafePrefix (depth : Nat) :=
  ∀ k, ∃ x, run δ Γ out σ env k = some x ∧ RecursiveExecution.Prefix (p.eval σ.outer) c depth x

theorem soundWith (frame : MethodFrame n p)
    (stage : RecursiveExecution.Stage n Key Atom) (depth : Nat)
    (valid : ValidDecls δ) (ok : inferWith δ p Γ ctx src frame stage = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ k g, Reachable δ σ src.requires g →
      Ready δ σ p (instantiate δ σ out.requires out.methods k) g) ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  unfold inferWith at ok
  obtain ⟨cat, prepared, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, checked, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨clauses, solution⟩ := typed
  have all := linkedUsing δ σ p frame prepared valid clauses
  have args (k : Nat) := supply_valid (Γ := Γ) (ctx := ctx) (env := env) δ σ p
    (instantiate δ σ src.requires cat k) σ.nominal inputs src.requires (fun q h => (all k _ (.root q h)).1)
  constructor
  · intro k
    obtain ⟨actual, supplied, related⟩ := args k
    have good := RecursiveExecution.validUsing stage 0 _ _ _ _ _ _ _ _ actual k checked solution related
    rw [protocol_eq] at good
    refine ⟨_, ?_, RecursiveExecution.prefix_of_valid c depth _ good⟩
    simp only [run, supplied]
    rfl
  · obtain ⟨actual, _, related⟩ := args 0
    exact ⟨fun k g h => (all k g h).1, fun g h => (all 0 g h).2, (RecursiveExecution.soundUsing stage _ _ _ _ _ _ _ _ actual depth
      valid.1 checked solution related).2⟩

theorem soundUsing (stage : RecursiveExecution.Stage n Key Atom) (depth : Nat)
    (valid : ValidDecls δ) (ok : inferUsing δ p Γ ctx src stage = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core :=
  let h := soundWith δ p Γ ctx src out σ c env bare stage depth valid ok typed inputs
  ⟨h.1, h.2.2⟩

theorem sound (depth : Nat)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core :=
  soundUsing δ p Γ ctx src out σ c env RecursiveExecution.unchanged depth valid ok typed inputs

omit [DecidableEq Key] in
/-- Two uses in the same scope can have different outer assignments,
result bounds, demand order and even different clients. At any shared
ground key they agree on the actual dictionary outputs, including rows
projected through arbitrary chains of where requirements. -/
private theorem unique_outputs {β : Type} (τ : Assignment n Key β)
    (same : scope δ σ = scope δ τ) {left right : List Goal}
    (l : ∀ g, Reachable δ σ left g → Resolved δ σ g)
    (r : ∀ g, Reachable δ τ right g → Resolved δ τ g)
    (g : Goal) (a : Reachable δ σ left g) (b : Reachable δ τ right g) :
    σ.output g = τ.output g ∧ σ.row g = τ.row g := by
  obtain ⟨_, first, _, i, sel, row⟩ := l g a
  obtain ⟨_, second, _, j, other, row'⟩ := r g b
  constructor
  · have e : ∀ (u v : Roles.AssocEnv) (_ : u = v)
        (hu : Roles.WellFormed u.cores) (hv : Roles.WellFormed v.cores),
        Roles.assocOf u δ.core.roles.roles hu g (δ.core.roles.result g.role) =
        Roles.assocOf v δ.core.roles.roles hv g (δ.core.roles.result g.role) := by
      intro u v eq hu hv
      cases eq
      rfl
    exact Option.some.inj (first.symm.trans ((e _ _ same _ _).trans second))
  · have eq : i = j := List.singleton_inj.mp
      (sel.symm.trans ((congrArg (fun u : Roles.AssocEnv => Roles.candidates u.cores g) same).trans other))
    subst j
    rw [← row, ← row']
    unfold effects
    apply congrArg (δ.effects i (premises i g))
    funext idx
    let child := i.constraints[idx].subst (premises i g)
    have ca : child ∈ children δ σ g := by
      unfold children
      rw [sel]
      exact List.mem_map_of_mem (List.getElem_mem _)
    have cb : child ∈ children δ τ g := by
      unfold children
      rw [other]
      exact List.mem_map_of_mem (List.getElem_mem _)
    exact (unique_outputs τ same l r child (.child a ca) (.child b cb)).2
termination_by Roles.argsSize g.args
decreasing_by exact smaller δ σ g child ca

theorem resolved_at (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx src = some out) (typed : Instance δ (scheme δ Γ out) σ c) :
    ∀ g, Reachable δ σ src.requires g → Resolved δ σ g := by
  unfold infer at ok
  obtain ⟨cat, prepared, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  exact fun q h => (linked δ σ p prepared valid typed.1 0 q h).2

theorem coherent {β : Type} (p' : Protocol Key Atom β) (Γ' : List Layout)
    (ctx' : Ctx n Key (Nat ⊕ β)) (src' : Source n Key Atom) (out' : Artifact δ Γ' β)
    (τ : Assignment n Key β) (c' : CoreComp n Key)
    (valid : ValidDecls δ) (same : scope δ σ = scope δ τ)
    (ok : infer δ p Γ ctx src = some out) (typed : Instance δ (scheme δ Γ out) σ c)
    (ok' : infer δ p' Γ' ctx' src' = some out') (typed' : Instance δ (scheme δ Γ' out') τ c')
    (g : Goal) (a : Reachable δ σ src.requires g) (b : Reachable δ τ src'.requires g) :
    σ.output g = τ.output g ∧ σ.row g = τ.row g := by
  exact unique_outputs δ σ τ same (resolved_at δ p Γ ctx src out σ c valid ok typed)
    (resolved_at δ p' Γ' ctx' src' out' τ c' valid ok' typed') g a b

end Yulang.UnifiedInference.QualifiedExecution
