import Yulang.WindowArrowImageAssurance
import Yulang.WindowArrowImageTyping

/-!
# Closing a client with checked recursive function bodies

The source has no input jobs. Its outer slots are the actual functions
of the code image, in declaration order. Put every body's constraint
into the published scheme, sharing the protocol parameters with the
client, helpers and methods. Derive the semantic environment relation
from those constraints, including for mutually recursive bodies.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image.Closed

open DictionaryParameters (Decls Assignment)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (Model rowView CoreComp)
open QualifiedJudgment (Agrees)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}

structure UnitCode (n : Nat) (Key α : Type) where
  lib : Library n Key
  signatures : Signatures α
  indices : List Nat
  helpers : Helpers.Programs n Key Word
  methods : Link.Bodies n Key Word
  requires : List Roles.Goal
  body : Program n Key Word

variable (u : UnitCode n Key α)

def source : Assurance.Source n Key Word α :=
  ⟨(declarations u.signatures (slots u.lib)).map Sum.inl,
    u.indices,u.helpers,u.methods,u.requires,u.body⟩

def inputs := references (n := n) (Key := Key) (slots u.lib)

variable (δ : Decls n Key Word) (p : Protocol Key Word α)
    (σ : Assignment n Key α)

theorem agreed :
    Agrees δ σ p σ.nominal (Assurance.query (source u)).ctx
      (bindings u.signatures σ.outer (slots u.lib)) := by
  unfold Agrees
  have related := (exact_declarations u.signatures σ.outer (p.eval σ.outer)
    (slots u.lib)).rename (Sum.inr : α → Nat ⊕ α)
      (DictionaryParameters.assign δ σ σ.nominal ∘ Sum.inr) rfl
  simpa [source, Assurance.query, Capture.context, RecursiveEffects.SchemeEnv.rename,
    Function.comp_def] using related

variable [DecidableEq Key]

theorem outer
    (checked : Checked u.signatures σ.outer u.lib (p.eval σ.outer)) :
    Link.Outer δ σ (machine u.lib) p σ.nominal (Assurance.query (source u)).ctx (inputs u) :=
  ⟨_,agreed u δ p σ,checked.inputs⟩

def includeBodies (s : Scheme n Key α) : Scheme n Key α :=
  let extra := check u.signatures u.lib p
  {s with result := .and (extra.rename (fun i => some (.inr (.inr i)))) s.result}

theorem instance_iff (s : Scheme n Key α) (c : CoreComp n Key) :
    QualifiedExecution.Instance δ (includeBodies u p s) σ c ↔
      Checked u.signatures σ.outer u.lib (p.eval σ.outer) ∧
      QualifiedExecution.Instance δ s σ c := by
  rw [← check_iff]
  unfold QualifiedExecution.Instance includeBodies Instance
  rw [RecursiveEffects.Formula.Holds,RecursiveEffects.Formula.holds_rename]
  exact and_left_comm

def compile (cut : Nat) (left right : List (Client n Key Word α)) :
    Option (Scheme n Key α) :=
  (Assurance.compile δ (machine u.lib) p (source u) cut left right).map (includeBodies u p)

def Typing (c : CoreComp n Key) :=
  Checked u.signatures σ.outer u.lib (p.eval σ.outer) ∧
  Assurance.Typing δ (machine u.lib) (source u) σ (p.eval σ.outer)
    (bindings u.signatures σ.outer (slots u.lib)) c

theorem compile_iff (cut : Nat) (left right : List (Client n Key Word α))
    (c : CoreComp n Key) (valid : DictionaryParameters.ValidDecls δ) :
    Assurance.Admits δ σ (compile u δ p cut left right) c ↔ Typing u δ p σ c := by
  have eq := Assurance.compile_iff (M := machine u.lib) (c := c)
    cut left right valid (agreed u δ p σ)
  rw [Typing, ← eq, compile]
  cases Assurance.compile δ (machine u.lib) p (source u) cut left right <;>
    simp [Assurance.Admits, instance_iff]

omit [DecidableEq Key] in
theorem globals_eq : (prepare u.lib).globals = (inputs u).map load :=
  (load_references _).symm

def inherited :=
  Shared.install u.helpers (u.indices.map fun i => (prepare u.lib).globals[i]?.getD .stuck)

omit [DecidableEq Key] in
theorem inherited_eq :
    inherited u = Shared.captured (source u) (inputs u) := by
  rw [inherited, globals_eq, Shared.captured, Capture.jobs, List.map_map]
  apply congrArg (Shared.install u.helpers)
  apply List.map_congr_left
  intro i _
  rw [List.getElem?_map]
  cases h : (inputs u)[i]? <;> simp [load,h]

/-- Only the siblings' static requirements enter the shared table. The
client's initial environment comes from function addresses, so this route
also avoids converting any previously built reference job at startup. -/
def cache (left right : List (Client n Key Word α)) :=
  let goals := left.flatMap Client.requires ++ u.requires ++ right.flatMap Client.requires
  Shared.table δ σ u.methods (inherited u) goals

def boot (left right : List (Client n Key Word α)) : Option (State n Key Word) :=
  (Shared.args (cache u δ σ left right) σ.nominal (prepare u.lib).globals u.requires).map
    fun jobs => ⟨.code u.body jobs,[]⟩

omit [DecidableEq Key] in
theorem cache_eq (left right : List (Call n Key Word α)) :
    cache u δ σ (left.map Call.query) (right.map Call.query) =
      Shared.joint δ σ u.methods (Shared.captured (source u) (inputs u))
        (Assurance.calls (source u) (inputs u) left right) := by
  simp [cache, inherited_eq, Shared.joint, Assurance.calls, Assurance.query, source,
    List.flatMap_map]

omit [DecidableEq Key] in
theorem boot_eq (left right : List (Call n Key Word α)) :
    boot u δ σ (left.map Call.query) (right.map Call.query) =
      Shared.run δ σ (source u) (inputs u) left right := by
  simp only [boot, cache_eq, globals_eq, Shared.run, Shared.batch]
  rw [List.getElem?_map]
  have pos : (Assurance.calls (source u) (inputs u) left right)[left.length]? =
      some ⟨Assurance.query (source u), inputs u⟩ := by simp [Assurance.calls]
  rw [pos]
  rfl

def siblingCalls (queries : List (Client n Key Word α)) :
    List (Call n Key Word α) := queries.map fun q => ⟨q,[]⟩

omit [DecidableEq Key] in
theorem queries (qs : List (Client n Key Word α)) : (siblingCalls qs).map Call.query = qs := by
  simp [siblingCalls,Function.comp_def]

def reference :=
  Link.start δ σ ((Assurance.query (source u)).code u.methods)
    (Assurance.captured (source u) (inputs u)) (inputs u)

omit [DecidableEq Key] in
theorem reference_eq (left right : List (Client n Key Word α)) :
    boot u δ σ left right = (reference u δ σ).map start := by
  have eq := boot_eq u δ σ (siblingCalls left) (siblingCalls right)
  rw [queries,queries,Shared.run_eq,Assurance.run_eq] at eq
  exact eq

omit [DecidableEq Key] in
theorem failed_iff (left right : List (Client n Key Word α)) :
    boot u δ σ left right = none ↔ reference u δ σ = none := by
  simp [reference_eq]

/-- Before any type assumptions, the interpreter without representation
changes agrees with the reference interpreter, including error paths. -/
theorem observation_iff (left right : List (Client n Key Word α))
    (log : Transcript n Key Word) (h : Head n Key Word) :
    (∃ first, boot u δ σ left right = some first ∧ Dialogue (prepare u.lib) log first h) ↔
    (∃ x, reference u δ σ = some x ∧ Reference (machine u.lib) log x h) := by
  rw [reference_eq]
  cases reference u δ σ <;> simp [dialogue_iff, start_eq]
  rfl

def Callable (i : Nat) : Prop :=
  Has (machine u.lib) (p.eval σ.outer) (arrow u.signatures σ.outer i) (.external (address i)) ∧
  ∀ x : Work n Key Word,
    Typed (machine u.lib) (p.eval σ.outer) (domain u.signatures σ.outer i) x.read →
    SafeState (prepare u.lib) (p.eval σ.outer) (codomain u.signatures σ.outer i)
      ⟨invoke (prepare u.lib) (address i) x,[]⟩

theorem callable (checked : Checked u.signatures σ.outer u.lib (p.eval σ.outer))
    {i : Nat} (mem : i ∈ slots u.lib) : Callable u p σ i := by
  have typed := checked.functions i mem
  refine ⟨typed,?_⟩
  intro x arg
  apply safety
  rw [read_fresh, invoke_eq]
  exact Has.call typed arg

structure Guarantee (u : UnitCode n Key α) (δ : Decls n Key Word) (p : Protocol Key Word α)
    (left right : List (Client n Key Word α)) (published : Scheme n Key α)
    (σ : Assignment n Key α) (c : CoreComp n Key) : Prop where
  exact : ∀ τ d, QualifiedExecution.Instance δ published τ d ↔ Typing u δ p τ d
  functions : ∀ i ∈ slots u.lib, Callable u p σ i
  methods : ∀ g, DictionaryParameters.Reachable δ σ u.requires g →
    DictionaryParameters.Resolved δ σ g ∧ ∃ w, cache u δ σ left right g = some w ∧
      SafeState (prepare u.lib) (p.eval σ.outer)
        (RecursiveExecution.pureType (DictionaryParameters.methodType δ σ g)) ⟨w,[]⟩
  safe : ∃ first, boot u δ σ left right = some first ∧ reference u δ σ = some first.read ∧
    (∀ log h, Dialogue (prepare u.lib) log first h ↔ Reference (machine u.lib) log first.read h) ∧
    ∀ last, Follows (prepare u.lib) (p.eval σ.outer) first last →
      SafeState (prepare u.lib) (p.eval σ.outer) c last ∧
      ∀ d, QualifiedExecution.Instance δ published σ d →
        SafeState (prepare u.lib) (p.eval σ.outer) d last

variable {u δ p σ} {left right : List (Client n Key Word α)}
    {published : Scheme n Key α} {c : CoreComp n Key}

/-- No assumed environment, no assumed termination, no chosen runtime
callbacks. An instance of the integrated scheme suffices to discharge
the obligations for the entire (possibly cyclic) function table. -/
theorem sound {cut : Nat}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : compile u δ p cut left right = some published)
    (typed : QualifiedExecution.Instance δ published σ c) :
    Guarantee u δ p left right published σ c := by
  have all (τ : Assignment n Key α) (d : CoreComp n Key) :
      QualifiedExecution.Instance δ published τ d ↔ Typing u δ p τ d := by
    rw [← compile_iff u δ p τ cut left right d valid,ok]
    simp [Assurance.Admits]
  obtain ⟨s,compiled,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨checked,client⟩ := (instance_iff u δ p σ s c).mp typed
  have supplied := outer u δ p σ checked
  have base := Image.sound (left := siblingCalls left) (right := siblingCalls right)
    (cut := cut) valid (by rw [queries,queries]; exact compiled) client supplied
  refine ⟨all,fun i mem => callable u p σ checked mem,?_,?_⟩
  · intro g reach
    obtain ⟨resolved,w,hit,safe⟩ := base.methods g reach
    refine ⟨resolved,w,?_,safe⟩
    rw [← queries left, ← queries right, cache_eq]
    exact hit
  · obtain ⟨first,launched,linked,same,paths⟩ := base.safe
    refine ⟨first,?_,linked,same,?_⟩
    · rw [← queries left, ← queries right, boot_eq]
      exact launched
    · intro last path
      obtain ⟨good,others⟩ := paths _ path
      exact ⟨good,fun d inst => others d ((instance_iff u δ p σ s d).mp inst).2⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image.Closed
