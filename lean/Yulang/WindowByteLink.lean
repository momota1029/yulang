import Yulang.WindowByteSimulation
import Yulang.Assured

/-!
# Linking once, with instruction addresses

The graph builder consumes the same goal order as `Windows.Shared`.
Helpers extend the old environment by one cons. Every method body has
already been compiled when its dictionary is installed, even when several
ground goals use the same method. No operation traverses a linked job to
compile the code in its children.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

open DictionaryParameters
open Roles (Goal Impl Subst candidates)
open Byte (PC build read_build)
open Image (Word)

variable {n : Nat} {Key α : Type}

abbrev Env (n : Nat) (Key : Type) := List (Work n Key)
abbrev Cache (n : Nat) (Key : Type) := Goal → Option (Work n Key)

def order {W : Type} (make : (Goal → Option W) → Goal → Option W) :
    List Goal → Goal → Option W
  | [] => fun _ => none
  | g :: gs =>
    let rest := order make gs
    let head := make rest g
    fun q => if g = q then head else rest q

theorem shared_order (δ : Decls n Key Word) (σ : Assignment n Key α)
    (bodies : Link.Bodies n Key Word) (env : Shared.Env n Key Word) (roots : List Goal) :
    Shared.table δ σ bodies env roots =
      order (Shared.entry δ σ bodies env) ((closure δ σ roots).mergeSort before) := by
  unfold Shared.table
  generalize (closure δ σ roots).mergeSort before = gs
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [order,← ih]; rfl

/-- Preload the finite method catalogue. Repeated occurrences of one
implementation in the catalogue must have the same body, because the
source also resolves by the implementation value. -/
abbrev Methods (n : Nat) (Key : Type) := List (Impl × Option (PC n Key Word))

def preload (xs : List Impl) (bodies : Link.Bodies n Key Word) : Methods n Key :=
  xs.map fun i => (i, (bodies i).map build)

def resolve (bodies : Methods n Key) (i : Impl) : Option (PC n Key Word) :=
  (bodies.lookup i).join

theorem resolve_eq (xs : List Impl) (bodies : Link.Bodies n Key Word)
    (i : Impl) (hi : i ∈ xs) :
    resolve (preload xs bodies) i = (bodies i).map build := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : i = x
    · subst x; simp [preload,resolve]
    · simp [preload,resolve,List.lookup_cons,eq] at hi ih ⊢
      rw [beq_eq_false_iff_ne.mpr eq]
      exact ih hi

def install : List (PC n Key Word) → Env n Key → Env n Key
  | [], env => env
  | h :: hs, env => install hs (.code h env :: env)

theorem install_eq (hs : Helpers.Programs n Key Word) (env : Env n Key) :
    (install (hs.map build) env).map Work.tree =
      Shared.install hs (env.map Work.tree) := by
  induction hs generalizing env with
  | nil => rfl
  | cons h hs ih =>
    rw [List.map_cons,install,ih,Shared.install,List.map_cons,Work.tree,read_build]

def args (cache : Cache n Key) (θ : Subst) (env : Env n Key) :
    List Goal → Option (Env n Key)
  | [] => some env
  | q :: qs => do
    let x ← cache (q.subst θ)
    return x :: (← args cache θ env qs)

theorem args_eq {fast : Cache n Key} {slow : Shared.Cache n Key Word}
    (θ : Subst) (env : Env n Key) (qs : List Goal)
    (same : ∀ q, (fast q).map Work.tree = slow q) :
    (args fast θ env qs).map (List.map Work.tree) = Shared.args slow θ (env.map Work.tree) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [args,Shared.args,← same,← ih]
    cases fast (q.subst θ) <;> cases args fast θ env qs <;> rfl

variable (δ : Decls n Key Word) (σ : Assignment n Key α)

def entry (bodies : Methods n Key) (env : Env n Key) (cache : Cache n Key) (g : Goal) :
    Option (Work n Key) :=
  match candidates (scope δ σ).cores g with
  | [i] => do
    let body ← resolve bodies i
    let inputs ← args cache (premises i g) env i.constraints
    return .code body inputs
  | _ => none

theorem entry_eq (bodies : Link.Bodies n Key Word) (env : Env n Key)
    {fast : Cache n Key} {slow : Shared.Cache n Key Word}
    (same : ∀ q, (fast q).map Work.tree = slow q) (g : Goal) :
    (entry δ σ (preload δ.library.cores bodies) env fast g).map Work.tree =
      Shared.entry δ σ bodies (env.map Work.tree) slow g := by
  unfold entry Shared.entry
  cases found : candidates (scope δ σ).cores g with
  | nil => rfl
  | cons i more =>
    cases more with
    | cons => rfl
    | nil =>
      have seen := (Roles.mem_candidates.mp (found ▸ List.mem_singleton_self i :
        i ∈ candidates (scope δ σ).cores g)).1
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp seen
      have hv : j.impl ∈ δ.library.cores :=
        List.mem_map_of_mem (List.mem_filter.mp hj).1
      dsimp only
      rw [resolve_eq δ.library.cores bodies _ hv,← args_eq _ env _ same]
      cases bodies j.impl <;> cases args fast (premises j.impl g) env j.impl.constraints <;>
        simp [Work.tree,read_build]

def table (bodies : Methods n Key) (env : Env n Key) (roots : List Goal) : Cache n Key :=
  order (entry δ σ bodies env) ((closure δ σ roots).mergeSort before)

theorem table_eq (bodies : Link.Bodies n Key Word) (env : Env n Key) (roots : List Goal) (g : Goal) :
    (table δ σ (preload δ.library.cores bodies) env roots g).map Work.tree =
      Shared.table δ σ bodies (env.map Work.tree) roots g := by
  rw [table,shared_order]
  generalize (closure δ σ roots).mergeSort before = gs
  induction gs generalizing g with
  | nil => rfl
  | cons h gs ih =>
    simp only [order]
    split
    · exact entry_eq δ σ bodies env ih h
    · exact ih g

structure Code (n : Nat) (Key : Type) where
  runtime : Runtime n Key
  body : PC n Key Word
  helpers : List (PC n Key Word)
  methods : Methods n Key
  indices : List Nat
  requires : List Goal
  roots : List Goal

def lower (c : Certified.Code n Key) : Code n Key :=
  ⟨assemble c.runtime,build c.entry.body,c.entry.helpers.map build,
    preload δ.library.cores c.entry.methods,c.entry.indices,c.entry.requires,c.roots⟩

def capture (env : Env n Key) (indices : List Nat) : Env n Key :=
  indices.map fun i => env[i]?.getD .stuck

theorem capture_eq (env : Env n Key) (indices : List Nat) :
    (capture env indices).map Work.tree =
      indices.map fun i => (env.map Work.tree)[i]?.getD .stuck := by
  rw [capture,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [List.getElem?_map,Function.comp_apply]
  cases env[i]? <;> simp [Work.tree]

def link (c : Code n Key) (outer : Env n Key) : Option (State n Key) :=
  let inputs := c.runtime.globals ++ outer
  let inherited := install c.helpers (capture inputs c.indices)
  let cache := table δ σ c.methods inherited c.roots
  (args cache σ.nominal inputs c.requires).map fun jobs => ⟨.code c.body jobs,[]⟩

def inputs (env : Certified.Env n Key) : Env n Key :=
  env.map (putWork ∘ Windows.load)

/-- In particular, matching absence of a dictionary or a dependency
is an equality of options. No declaration or typing premises enter here. -/
theorem link_equivalent (c : Certified.Code n Key) (env : Certified.Env n Key)
    (outer : Env n Key) (same : outer.map Work.tree = env.map Windows.load) :
    (link δ σ (lower δ c) outer).map State.tree =
      Certified.Code.run σ c δ env := by
  let jobs := (assemble c.runtime).globals ++ outer
  let hs := install (c.entry.helpers.map build) (capture jobs c.entry.indices)
  have inEq : jobs.map Work.tree = c.inputs env := by
    have gl : (assemble c.runtime).globals.map Work.tree = c.runtime.globals :=
      congrArg Image.Runtime.globals (assemble_eq c.runtime)
    simp only [jobs,Certified.Code.inputs,List.map_append,gl,same]
  have hEq : hs.map Work.tree = c.inherited env := by
    rw [install_eq, capture_eq, inEq]
    rfl
  have methods := table_eq δ σ c.entry.methods hs c.roots
  have roots := args_eq σ.nominal jobs c.entry.requires methods
  rw [inEq,hEq] at roots
  unfold Certified.Code.run Certified.Code.cache
  rw [← roots]
  change ((args (table δ σ (preload δ.library.cores c.entry.methods) hs c.roots)
    σ.nominal jobs c.entry.requires).map
    (fun xs => (⟨.code (build c.entry.body) xs, []⟩ : State n Key))).map State.tree = _
  cases args (table δ σ (preload δ.library.cores c.entry.methods) hs c.roots)
      σ.nominal jobs c.entry.requires <;> simp [State.tree,Work.tree,read_build]

theorem link_eq (c : Certified.Code n Key) (env : Certified.Env n Key) :
    (link δ σ (lower δ c) (inputs env)).map State.tree =
      Certified.Code.run σ c δ env := by
  apply link_equivalent
  simp [inputs,Function.comp_def,putWork_eq]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode
