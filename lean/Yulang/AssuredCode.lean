import Yulang.AssuredContext

/-!
# What is executed after elaboration

The emitted code contains a prepared function image, the body with
its capture indices and dictionary slots, and the joint set of roots.
It contains neither the type environment Γ nor any neighboring caller.
`start_eq` identifies its launch with the slow per-use dictionary linker.
No success, type or termination hypothesis is necessary for that identity.
-/
namespace Yulang.UnifiedInference.Certified

open ArrowPackets ArrowPackets.Windows ArrowPackets.Windows.Image
open DictionaryParameters (Decls Assignment ValidDecls)
open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open QualifiedJudgment (Agrees Bindings)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}

variable (Δ : Declarations n Key α) (Γ : Context n Key α) (e : Expr n Key)
    (σ : Assignment n Key α)
    (left right : List (Client n Key Word α))


structure Code (n : Nat) (Key : Type) where
  runtime : Runtime n Key
  entry : Expr n Key
  roots : List Roles.Goal

def emit : Code n Key :=
  ⟨prepare Δ.lib,e,left.flatMap Client.requires ++ e.requires ++ right.flatMap Client.requires⟩

namespace Code

variable (code : Code n Key) (δ : Decls n Key Word) (env : Env n Key)

def inputs := code.runtime.globals ++ env.map load

def inherited := Shared.install code.entry.helpers
  (code.entry.indices.map fun i => (inputs code env)[i]?.getD .stuck)

def cache := Shared.table δ σ code.entry.methods (inherited code env) code.roots

def run : Option (State n Key Word) :=
  (Shared.args (cache σ code δ env) σ.nominal (inputs code env) code.entry.requires).map
    fun jobs => ⟨.code code.entry.body jobs,[]⟩

end Code

variable (env : Env n Key)

def referenceRun :=
  Link.start Δ.dictionaries σ ((Assurance.query (source Δ Γ e)).code e.methods)
    (Assurance.captured (source Δ Γ e) (extend Δ env)) (extend Δ env)

theorem inputs_eq :
    (emit Δ e left right).inputs env = (extend Δ env).map load := by
  simp only [Code.inputs,extend,List.map_append,emit,load_references]; rfl

theorem inherited_eq :
    (emit Δ e left right).inherited env =
      Shared.captured (source Δ Γ e) (extend Δ env) := by
  rw [Code.inherited,inputs_eq,Shared.captured,Capture.jobs,List.map_map]
  change Shared.install e.helpers _ = Shared.install e.helpers _
  apply congrArg (Shared.install e.helpers)
  apply List.map_congr_left
  intro i _
  rw [List.getElem?_map]
  cases h : (extend Δ env)[i]? <;> simp [load,h]

theorem cache_eq (a b : List (Call n Key Word α)) :
    Code.cache σ (emit Δ e (a.map Call.query) (b.map Call.query)) Δ.dictionaries env =
      Shared.joint Δ.dictionaries σ e.methods (Shared.captured (source Δ Γ e) (extend Δ env))
        (Assurance.calls (source Δ Γ e) (extend Δ env) a b) := by
  rw [Code.cache,inherited_eq Δ Γ]
  simp [Shared.joint,Assurance.calls,Assurance.query,source,Closed.source,image,
    emit,List.flatMap_map]

theorem batch_eq (a b : List (Call n Key Word α)) :
    Code.run σ (emit Δ e (a.map Call.query) (b.map Call.query)) Δ.dictionaries env =
      Shared.run Δ.dictionaries σ (source Δ Γ e) (extend Δ env) a b := by
  rw [Code.run,cache_eq Δ Γ,inputs_eq,Shared.run,Shared.batch,List.getElem?_map]
  have pos : (Assurance.calls (source Δ Γ e) (extend Δ env) a b)[a.length]? =
      some ⟨Assurance.query (source Δ Γ e), extend Δ env⟩ := by simp [Assurance.calls]
  rw [pos]
  rfl

theorem start_eq :
    Code.run σ (emit Δ e left right) Δ.dictionaries env =
      (referenceRun Δ Γ e σ env).map Windows.start := by
  have h := batch_eq Δ Γ e σ env (Closed.siblingCalls left) (Closed.siblingCalls right)
  rw [Closed.queries,Closed.queries,Shared.run_eq,Assurance.run_eq] at h
  exact h

theorem link_failed :
    Code.run σ (emit Δ e left right) Δ.dictionaries env = none ↔
      referenceRun Δ Γ e σ env = none := by
  rw [start_eq Δ Γ]
  simp

theorem observations [DecidableEq Key] (log : Transcript n Key Word) (h : Head n Key Word) :
    (∃ s, Code.run σ (emit Δ e left right) Δ.dictionaries env = some s ∧
      Image.Dialogue (prepare Δ.lib) log s h) ↔
    (∃ x, referenceRun Δ Γ e σ env = some x ∧ Reference (machine Δ.lib) log x h) := by
  rw [start_eq Δ Γ]
  cases referenceRun Δ Γ e σ env <;> simp [Image.dialogue_iff,Windows.start_eq]
  rfl

end Yulang.UnifiedInference.Certified
