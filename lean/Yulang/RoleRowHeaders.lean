import Yulang.LinkedMembers

/-! §6.1. Construct a multi-method dictionary signature from headers.
For one shared associated row a projection must name its declaration.
A syntactically free result-row variable supplies no dictionary slot. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RoleRowHeaders

open DictionaryParameters
open FieldInference (Layout)
open RecursiveRows (SetRow)
open InfiniteOperationalCorrespondence (CoreComp)
open InfiniteRowHygiene (emptyRow)

variable {n : Nat} {Key Atom α : Type}

inductive Row (n : Nat) (Key : Type) where
  | omitted
  | fixed (bound : SetRow n Key)
  | associated (name : Nat)
  | free (name : Nat)

def resolve (decl : Option Nat) : Row n Key → Option (Option (SetRow n Key))
  | .omitted => some (some emptyRow)
  | .fixed r => some (some r)
  | .associated name => if decl = some name then some none else none
  | .free _ => none

theorem projected (decl : Option Nat) (row : Row n Key) :
    resolve decl row = some none ↔ ∃ name, decl = some name ∧ row = .associated name := by
  cases row <;> simp [resolve]

structure Method (n : Nat) (Key : Type) where
  label : Nat
  layout : Layout
  command : Option Command
  arguments : List (InfiniteOperationalCorrespondence.CoreType n Key)
  row : Row n Key

structure Header (n : Nat) (Key : Type) where
  owner : Nat
  decl : Option Nat
  first : Method n Key
  second : Method n Key
  rest : List (Method n Key)

def signature (decl : Option Nat) (m : Method n Key) : Option (Signature n Key) :=
  (resolve decl m.row).map fun r => ⟨m.label, m.layout, m.command, m.arguments, r⟩

def compile (h : Header n Key) : Option (Bundle n Key) := do
  let a ← signature h.decl h.first
  let b ← signature h.decl h.second
  let rest ← h.rest.mapM (signature h.decl)
  return ⟨h.owner, a, b, rest⟩

theorem entries (h : Header n Key) (b : Bundle n Key) (ok : compile h = some b) :
    (h.first :: h.second :: h.rest).mapM (signature h.decl) = some b.methods := by
  unfold compile at ok
  obtain ⟨_, a, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, c, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_, d, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  simp [List.mapM_cons, a, c, d, Bundle.methods]

theorem no_free (h : Header n Key) (b : Bundle n Key) (ok : compile h = some b) :
    ∀ m ∈ h.first :: h.second :: h.rest, ∀ i, m.row ≠ .free i := by
  have eq := entries h b ok
  generalize h.first :: h.second :: h.rest = ms at eq ⊢
  generalize b.methods = ss at eq
  induction ms generalizing ss with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at eq
    obtain ⟨_, hx, next⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.mp next
    intro m mem i
    rcases List.mem_cons.mp mem with rfl | tail
    · intro free
      simp [signature, free, resolve] at hx
    · exact ih _ ht m tail i

variable (δ : Decls n Key Atom) (role : Nat)

def install (b : Bundle n Key) :=
  { δ with bundle := fun i => if i = role then some b else δ.bundle i }

variable (h : Header n Key) [DecidableEq Key] (p : OperationPackets.Protocol Key Atom α)
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)

def infer : Option (Σ b, Artifact (install δ role b) Γ α) :=
  (compile h).bind fun b =>
    (QualifiedExecution.infer (install δ role b) p Γ ctx src).map fun out => ⟨b, out⟩

theorem sound (b : Bundle n Key) (out : Artifact (install δ role b) Γ α)
    (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : infer δ role h p Γ ctx src = some ⟨b, out⟩)
    (typed : Instance (install δ role b) (scheme (install δ role b) Γ out) σ c)
    (inputs : EnvRel (install δ role b) p Γ ctx σ env) :
    SafePrefix (install δ role b) p Γ out σ c env depth ∧
    (h.first :: h.second :: h.rest).mapM (signature h.decl) = some b.methods ∧
    (∀ m ∈ h.first :: h.second :: h.rest, ∀ i, m.row ≠ .free i) ∧
    (∀ g, Reachable (install δ role b) σ src.requires g → Resolved (install δ role b) σ g) := by
  obtain ⟨bundle, compiled, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨artifact, checked, eq⟩ := Option.map_eq_some_iff.mp next
  cases eq
  have safe := QualifiedExecution.sound (install δ role b) p Γ ctx src out σ c env depth
    valid checked typed inputs
  exact ⟨safe.1, entries _ _ compiled, no_free _ _ compiled, safe.2.1⟩

end Yulang.UnifiedInference.QualifiedExecution.RoleRowHeaders
