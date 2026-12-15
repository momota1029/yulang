import Yulang.FileSearch
import Yulang.WithScope

/-! A qualified value reference at the root of a file. Resolve the
module path first. Compile the selected file's ordered declarations in
a lexical scope, keeping private definitions for its initializers but
not for the final read. No typed exports are supplied by the caller. -/
namespace Yulang.UnifiedInference.QualifiedExecution.FileModules

open FileSearch
open WithScope (Binding Scope push)
open FieldInference (Term Program Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

abbrev Body (n : Nat) (Key Atom : Type) := List (Binding n Key Atom)

def exports (ds : Body n Key Atom) := (ds.filter Binding.exported).map Binding.name

def install : Body n Key Atom → Scope → Scope
  | [], s => s
  | d :: ds, s => install ds (push s d.name d.exported)

theorem visible (ds : Body n Key Atom) (s : Scope) (name : Nat) :
    (install ds s name).isSome = true ↔ name ∈ exports ds ∨ (s name).isSome = true := by
  induction ds generalizing s with
  | nil => simp [install, exports]
  | cons d ds ih =>
    rw [install, ih]
    by_cases h : name = d.name <;> cases h' : d.exported <;>
      simp [exports, push, h, h']

def last : Program n Key Atom → Term n Key Atom
  | .last t => t
  | .bind _ p => last p

/-- A name in a client expression really denotes the chosen slot.
Private bindings shift the slot but cannot shadow it. -/
theorem selected (ds : Body n Key Atom) (inner outer : Scope) (name : Nat)
    (body : Program n Key Atom)
    (ok : WithScope.emit (.var name) inner outer ds = some body) :
    ∃ i, install ds outer name = some i ∧ last body = .var i := by
  induction ds generalizing inner outer body with
  | nil =>
    cases h : outer name with
    | none => simp [WithScope.emit, WithScope.resolve, h] at ok
    | some i =>
      simp [WithScope.emit, WithScope.resolve, h] at ok
      subst body
      exact ⟨i, h, rfl⟩
  | cons d ds ih =>
    rw [WithScope.emit] at ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    exact ih _ _ tail ht

variable (disk : Disk (Body n Key Atom)) (entry : Path) (root : File (Body n Key Atom))
    (path : List String) (name : Nat) (outer : Scope)

def link : Option (Program n Key Atom) := do
  let file ← follow disk [] true entry root path
  guard (exports file.body).Nodup
  WithScope.emit (.var name) (WithScope.mask file.body outer) (fun _ => none) file.body

def Linked (body : Program n Key Atom) : Prop :=
  ∃ file, Route disk [] true entry root file path ∧
    (exports file.body).Nodup ∧ name ∈ exports file.body ∧
    ∃ i, install file.body (fun _ => none) name = some i ∧ last body = .var i

theorem linked (body : Program n Key Atom)
    (ok : link disk entry root path name outer = some body) :
    Linked disk entry root path name body := by
  obtain ⟨file, found, step⟩ := Option.bind_eq_some_iff.mp ok
  by_cases unique : (exports file.body).Nodup
  · simp [guard, unique] at step
    obtain ⟨i, hi, lastEq⟩ := selected _ _ _ _ _ step
    have member := (visible file.body (fun _ => none) name).mp (by simp [hi])
    exact ⟨file, (follow_exact ..).mp found, unique, by simpa using member, i, hi, lastEq⟩
  · simp [guard, unique, failure] at step

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)

def infer : Option (Artifact δ Γ α) :=
  (link disk entry root path name outer).bind fun body =>
  QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer disk entry root path name outer δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ body, Linked disk entry root path name body ∧
      QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩ = some out) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨body, found, checked⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨body, linked _ _ _ _ _ _ body found, checked⟩,
    QualifiedExecution.sound δ p Γ ctx ⟨requires, .finish body⟩ out σ c env depth valid checked typed inputs⟩

end Yulang.UnifiedInference.QualifiedExecution.FileModules
