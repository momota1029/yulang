import Yulang.WindowArrowAbort

/-!
# A closed client using the strict fatal primitive

The client's outer scope consists of the builtin followed by all
functions of the image. As usual, required dictionaries precede that
scope at execution time. Helpers may capture the builtin by index.
The calling convention of image code is unchanged. A library body
can receive the builtin as an ordinary higher-order argument.

Compilation includes every library body's obligations, and boot
builds the original address table and the shared dictionaries without
executing the reference interpreter.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image.Closed.WithAbort

open DictionaryParameters (Decls Assignment)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}
    (u : UnitCode n Key α) (δ : Decls n Key Word) (p : Protocol Key Word α)
    (σ : Assignment n Key α)

def source := Abort.provide (Closed.source u)
def inputs : Link.Jobs n Key Word := .value .abort :: Closed.inputs u
def globals : Shared.Env n Key Word := .value .abort :: (prepare u.lib).globals

def cache (left right : List (Client n Key Word α)) :=
  let inherited := Shared.install u.helpers (u.indices.map fun i => (globals u)[i]?.getD .stuck)
  let goals := left.flatMap Client.requires ++ u.requires ++ right.flatMap Client.requires
  Shared.table δ σ u.methods inherited goals

def boot (left right : List (Client n Key Word α)) : Option (State n Key Word) :=
  (Shared.args (cache u δ σ left right) σ.nominal (globals u) u.requires).map
    fun jobs => ⟨.code u.body jobs,[]⟩

theorem globals_eq : globals u = (inputs u).map load := by
  rw [globals,inputs,Closed.globals_eq,List.map_cons,load,encode]

theorem cache_eq (left right : List (Call n Key Word α)) :
    cache u δ σ (left.map Call.query) (right.map Call.query) =
      Shared.joint δ σ u.methods (Shared.captured (source u) (inputs u))
        (Assurance.calls (source u) (inputs u) left right) := by
  have inherited : Shared.install u.helpers (u.indices.map fun i => (globals u)[i]?.getD .stuck) =
      Shared.captured (source u) (inputs u) := by
    rw [globals_eq, Shared.captured, Capture.jobs, List.map_map]
    apply congrArg (Shared.install u.helpers)
    apply List.map_congr_left
    intro i _
    rw [List.getElem?_map]
    cases h : (inputs u)[i]? <;> simp [load,h]
  simp [cache, inherited, Shared.joint, Assurance.calls, Assurance.query, source,
    Abort.provide, Closed.source, List.flatMap_map]

theorem boot_eq (left right : List (Call n Key Word α)) :
    boot u δ σ (left.map Call.query) (right.map Call.query) =
      Shared.run δ σ (source u) (inputs u) left right := by
  simp only [boot, cache_eq, globals_eq, Shared.run, Shared.batch]
  rw [List.getElem?_map]
  have pos : (Assurance.calls (source u) (inputs u) left right)[left.length]? =
      some ⟨Assurance.query (source u),inputs u⟩ := by simp [Assurance.calls]
  rw [pos]
  rfl

private theorem after_arguments {table : Shared.Cache n Key Word} {env : Shared.Env n Key Word}
    {qs : List Roles.Goal} (ready : Shared.args table σ.nominal (globals u) qs = some env) :
    env[qs.length]? = some (.value .abort) := by
  induction qs generalizing env with
  | nil => cases ready; rfl
  | cons q qs ih =>
    rw [Shared.args] at ready
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_,jobs,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    exact ih jobs

theorem boot_slot {left right : List (Client n Key Word α)} {s : State n Key Word}
    (ready : boot u δ σ left right = some s) :
    ∃ env : Shared.Env n Key Word, s = ⟨.code u.body env,[]⟩ ∧
      env[u.requires.length]? = some (.value .abort) := by
  obtain ⟨env,jobs,rfl⟩ := Option.map_eq_some_iff.mp ready
  exact ⟨_,rfl,after_arguments u σ jobs⟩

def reference :=
  Link.start δ σ ((Assurance.query (source u)).code u.methods)
    (Assurance.captured (source u) (inputs u)) (inputs u)

theorem reference_eq (left right : List (Client n Key Word α)) :
    boot u δ σ left right = (reference u δ σ).map start := by
  have eq := boot_eq u δ σ (siblingCalls left) (siblingCalls right)
  rw [queries,queries,Shared.run_eq,Assurance.run_eq] at eq
  exact eq

theorem failed_iff (left right : List (Client n Key Word α)) :
    boot u δ σ left right = none ↔ reference u δ σ = none := by
  simp [reference_eq]

variable [DecidableEq Key]

theorem observation_iff (left right : List (Client n Key Word α))
    (log : Transcript n Key Word) (h : Head n Key Word) :
    (∃ first, boot u δ σ left right = some first ∧ Dialogue (prepare u.lib) log first h) ↔
    (∃ x, reference u δ σ = some x ∧ Reference (machine u.lib) log x h) := by
  rw [reference_eq]
  cases reference u δ σ <;> simp [dialogue_iff, start_eq]
  rfl

def compile (cut : Nat) (left right : List (Client n Key Word α)) :
    Option (Scheme n Key α) :=
  (Assurance.compile δ (machine u.lib) p (source u) cut left right).map (includeBodies u p)

def Typing (c : CoreComp n Key) :=
  Checked u.signatures σ.outer u.lib (p.eval σ.outer) ∧
  Assurance.Typing δ (machine u.lib) (source u) σ (p.eval σ.outer)
    (.mono (RecursiveExecution.pureType (Abort.arrow n Key)) ::
      bindings u.signatures σ.outer (slots u.lib)) c

theorem compile_iff (cut : Nat) (left right : List (Client n Key Word α))
    (c : CoreComp n Key) (valid : DictionaryParameters.ValidDecls δ) :
    Assurance.Admits δ σ (compile u δ p cut left right) c ↔ Typing u δ p σ c := by
  have eq := Abort.compile_iff (M := machine u.lib) (c := c)
    cut left right valid (agreed u δ p σ)
  rw [Typing,source, ← eq, compile,source]
  cases Assurance.compile δ (machine u.lib) p (Abort.provide (Closed.source u)) cut left right <;>
    simp [Assurance.Admits, instance_iff]

structure Guarantee (u : UnitCode n Key α) (δ : Decls n Key Word) (p : Protocol Key Word α)
    (left right : List (Client n Key Word α)) (published : Scheme n Key α)
    (σ : Assignment n Key α) (c : CoreComp n Key) : Prop where
  exact : ∀ τ d, QualifiedExecution.Instance δ published τ d ↔ Typing u δ p τ d
  functions : ∀ i ∈ slots u.lib, Callable u p σ i
  methods : ∀ g, DictionaryParameters.Reachable δ σ u.requires g →
    DictionaryParameters.Resolved δ σ g ∧ ∃ w, cache u δ σ left right g = some w ∧
      SafeState (prepare u.lib) (p.eval σ.outer)
        (RecursiveExecution.pureType (DictionaryParameters.methodType δ σ g)) ⟨w,[]⟩
  safe : ∃ env : Shared.Env n Key Word,
    let first : State n Key Word := ⟨.code u.body env,[]⟩
    boot u δ σ left right = some first ∧ env[u.requires.length]? = some (.value .abort) ∧
    reference u δ σ = some first.read ∧
    (∀ log h, Dialogue (prepare u.lib) log first h ↔ Reference (machine u.lib) log first.read h) ∧
    ∀ last, Follows (prepare u.lib) (p.eval σ.outer) first last →
      SafeState (prepare u.lib) (p.eval σ.outer) c last ∧
      ∀ d, QualifiedExecution.Instance δ published σ d →
        SafeState (prepare u.lib) (p.eval σ.outer) d last

variable {u δ p σ} {left right : List (Client n Key Word α)}
    {published : Scheme n Key α} {c : CoreComp n Key}

/-- All environments are built from the code. No proof obligation
is added for either the primitive or a helper that closes over it. -/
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
  have base := Fatal.image_sound (left := siblingCalls left) (right := siblingCalls right)
    (cut := cut) valid (by rw [queries,queries]; exact compiled) client (outer u δ p σ checked)
  refine ⟨all,fun i mem => callable u p σ checked mem,?_,?_⟩
  · intro g reach
    obtain ⟨resolved,w,hit,safe⟩ := base.methods g reach
    refine ⟨resolved,w,?_,safe⟩
    rw [← queries left, ← queries right, cache_eq]
    exact hit
  · obtain ⟨first,launched,linked,same,paths⟩ := base.safe
    have starts : boot u δ σ left right = some first := by
      rw [← queries left, ← queries right, boot_eq]
      exact launched
    obtain ⟨env,rfl,slot⟩ := boot_slot u δ σ starts
    refine ⟨env,starts,slot,linked,same,?_⟩
    intro last path
    obtain ⟨good,others⟩ := paths _ path
    exact ⟨good,fun d inst => others d ((instance_iff u δ p σ s d).mp inst).2⟩

/-- For a strict abort at the root, characterize *every* observable
outcome of the linked client by evaluating just its argument. The
runtime places the builtin after all the requested dictionaries. -/
theorem run_iff {env : Shared.Env n Key Word} {arg : Term n Key Word}
    (ready : boot u δ σ left right = some ⟨.code u.body env,[]⟩)
    (body : u.body = .finish (Abort.applyAt u.requires.length arg))
    {out : Head n Key Word} (fin : Terminal out) :
    (∃ m, (drive (prepare u.lib) m ⟨.code u.body env,[]⟩).read = out) ↔
      ∃ m, let obs := (drive (prepare u.lib) m ⟨.eval arg env,[]⟩).read
           Terminal obs ∧ Fatal.result (machine u.lib)
             (Fatal.pending u.requires.length (env.map Work.read)) obs = out := by
  obtain ⟨_,eq,slot⟩ := boot_slot u δ σ ready
  cases eq
  refine Iff.trans ?_ (Fatal.image_source_iff (prepare u.lib) slot arg fin)
  rw [body]
  constructor
  · rintro ⟨(_|m),seen⟩
    · rw [← seen,drive,tick,focus,Pulse.read] at fin
      contradiction
    · exact ⟨m,seen⟩
  · rintro ⟨m,seen⟩
    exact ⟨m+1,seen⟩

/-- Fully closed execution with no assumed slot, response, or
termination. Whenever the message computation returns a string, the
same string is delivered to the host from any surrounding stack. -/
theorem strict {cut : Nat} {arg : Term n Key Word}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : compile u δ p cut left right = some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (body : u.body = .finish (Abort.applyAt u.requires.length arg)) :
    ∃ env : Shared.Env n Key Word, boot u δ σ left right = some ⟨.code u.body env,[]⟩ ∧
      ∀ m d, drive (prepare u.lib) m ⟨.eval arg env,[]⟩ = .done (.leaf (.str d)) →
        ∀ stack, ∃ k, drive (prepare u.lib) k ⟨.code u.body env,stack⟩ = .abort (.str d) := by
  obtain ⟨env,start,slot,_⟩ := (sound valid ok typed).safe
  refine ⟨env,start,?_⟩
  intro m d value stack
  obtain ⟨k,seen⟩ := Fatal.image_strict (prepare u.lib) slot arg value stack
  rw [body]
  exact ⟨k+1,seen⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Image.Closed.WithAbort
