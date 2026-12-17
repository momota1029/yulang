import Yulang.WindowByteExchange

/-!
# Installing the shared graph directly on the array machine

Each helper and each method captures physical jobs and existing
addresses. No conversion traverses an installed environment. The only
input conversion is the caller-supplied list of ordinary jobs.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open DictionaryParameters
open Roles (Goal Impl Subst candidates)
open Byte (PC)
open Image (Word)

variable {n : Nat} {Key α : Type}

abbrev Env (n : Nat) (Key : Type) := List (Work n Key)
abbrev Cache (n : Nat) (Key : Type) := Goal → Option (Work n Key)

def install : List (PC n Key Word) → Env n Key → Env n Key
  | [], env => env
  | h :: hs, env => install hs (.code h env :: env)

def args (cache : Cache n Key) (θ : Subst) (env : Env n Key) :
    List Goal → Option (Env n Key)
  | [] => some env
  | q :: qs => do
    let x ← cache (q.subst θ)
    return x :: (← args cache θ env qs)

variable (δ : Decls n Key Word) (σ : Assignment n Key α)

def entry (bodies : Methods n Key) (env : Env n Key) (cache : Cache n Key) (g : Goal) :
    Option (Work n Key) :=
  match candidates (scope δ σ).cores g with
  | [i] => do
    let body ← resolve bodies i
    let inputs ← args cache (premises i g) env i.constraints
    return .code body inputs
  | _ => none

def table (bodies : Methods n Key) (env : Env n Key) (roots : List Goal) : Cache n Key :=
  order (entry δ σ bodies env) ((closure δ σ roots).mergeSort before)

def capture (env : Env n Key) (indices : List Nat) : Env n Key :=
  indices.map fun i => env[i]?.getD .stuck

def link (c : Code n Key) (outer : Env n Key) : Option (State n Key) :=
  let inputs := (prepare c.runtime).globals ++ outer
  let inherited := install c.helpers (capture inputs c.indices)
  let cache := table δ σ c.methods inherited c.roots
  (args cache σ.nominal inputs c.requires).map fun jobs => ⟨.code c.body jobs,.empty⟩


def run (Δ : Certified.Declarations n Key α) (code : Bytecode.Code n Key)
    (σ : Assignment n Key α) (env : Certified.Env n Key) :=
  link Δ.dictionaries σ code (env.map putWork)

def Pair (x : Work n Key) (y : Bytecode.Work n Key) :=
  x.Valid ∧ x.read = y.tree.read

def Agreement (xs : Env n Key) (ys : Bytecode.Env n Key) :=
  EnvValid xs ∧ xs.map Work.read = ys.map (Windows.Work.read ∘ Bytecode.Work.tree)

def Related (s : State n Key) (t : Bytecode.State n Key) :=
  s.Valid ∧ s.read = t.tree.read

variable {xs : Env n Key} {ys : Bytecode.Env n Key}
    {fast : Cache n Key} {slow : Bytecode.Cache n Key}

theorem Agreement.cons {x : Work n Key} {y : Bytecode.Work n Key}
    (p : Pair x y) (e : Agreement xs ys) : Agreement (x::xs) (y::ys) :=
  ⟨EnvValid.cons p.1 e.1,by rw [List.map_cons,List.map_cons,p.2,e.2];rfl⟩

theorem Agreement.append {xs' : Env n Key} {ys' : Bytecode.Env n Key}
    (a : Agreement xs ys) (b : Agreement xs' ys') : Agreement (xs++xs') (ys++ys') :=
  ⟨fun x m => (List.mem_append.mp m).elim (a.1 _) (b.1 _),
    by rw [List.map_append,List.map_append,a.2,b.2]⟩

theorem Agreement.code (p : PC n Key Word) (e : Agreement xs ys) :
    Pair (.code p xs) (.code p ys) :=
  ⟨.code e.1,by rw [Work.read,Bytecode.Work.tree,Windows.Work.read,List.map_map,e.2]⟩

theorem Agreement.install (ps : List (PC n Key Word)) (e : Agreement xs ys) :
    Agreement (Physical.install ps xs) (Bytecode.install ps ys) := by
  induction ps generalizing xs ys with
  | nil => exact e
  | cons p ps ih => exact ih (cons (code p e) e)

theorem Agreement.capture (is : List Nat) (e : Agreement xs ys) :
    Agreement (Physical.capture xs is) (Bytecode.capture ys is) := by
  constructor
  · intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact e.1.get i
  · unfold Physical.capture Bytecode.capture
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    have at_i := congrArg (fun a => a[i]?) e.2
    simp only [List.getElem?_map] at at_i
    simp only [Function.comp_apply]
    cases a : xs[i]? <;> cases b : ys[i]? <;> simp [a,b] at at_i
    · simp [Work.read,Bytecode.Work.tree,Windows.Work.read]
    · exact at_i

theorem options {A B : Type} {P : A → B → Prop} {x : Option A} {y : Option B}
    (h : Option.Rel P x y) :
    (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b ∧ P a b := by
  cases h with
  | none => exact .inl ⟨rfl,rfl⟩
  | some h => exact .inr ⟨_,_,rfl,rfl,h⟩

theorem Agreement.args (e : Agreement xs ys)
    (caches : ∀ q, Option.Rel Pair (fast q) (slow q))
    (θ : Subst) (qs : List Goal) :
    Option.Rel Agreement (Physical.args fast θ xs qs) (Bytecode.args slow θ ys qs) := by
  induction qs with
  | nil => exact .some e
  | cons q qs ih =>
    rw [Physical.args,Bytecode.args]
    rcases options (caches (q.subst θ)) with ⟨a,b⟩ | ⟨_,_,a,b,p⟩ <;> rw [a,b]
    · exact .none
    · rcases options ih with ⟨c,d⟩ | ⟨_,_,c,d,h⟩ <;> rw [c,d]
      · exact .none
      · exact .some (cons p h)

theorem Agreement.entry (e : Agreement xs ys)
    (caches : ∀ q, Option.Rel Pair (fast q) (slow q))
    (methods : Methods n Key) (g : Goal) :
    Option.Rel Pair (Physical.entry δ σ methods xs fast g)
      (Bytecode.entry δ σ methods ys slow g) := by
  unfold Physical.entry Bytecode.entry
  cases candidates (scope δ σ).cores g with
  | nil => exact .none
  | cons i rest =>
    cases rest with
    | cons => exact .none
    | nil =>
      dsimp only
      cases resolve methods i with
      | none => exact .none
      | some body =>
        rcases options (args e caches (premises i g) i.constraints) with
          ⟨a,b⟩ | ⟨_,_,a,b,h⟩ <;> rw [a,b]
        · exact .none
        · exact .some (code body h)

theorem Agreement.table (e : Agreement xs ys)
    (methods : Methods n Key) (roots : List Goal) (g : Goal) :
    Option.Rel Pair (Physical.table δ σ methods xs roots g)
      (Bytecode.table δ σ methods ys roots g) := by
  rw [Physical.table,Bytecode.table]
  generalize (closure δ σ roots).mergeSort before = gs
  induction gs generalizing g with
  | nil => exact .none
  | cons x more ih =>
    simp only [order]
    split
    · exact entry δ σ e ih methods x
    · exact ih _

theorem globals (R : Bytecode.Runtime n Key) :
    Agreement (prepare R).globals R.globals := by
  refine ⟨(prepare R).globals_valid,?_⟩
  rw [globals_eq,R.installed,← List.map_map,Bytecode.tree_handles,Image.read_handles]
  simp [prepare,Bytecode.Runtime.tree,Image.slots]

theorem external (env : Certified.Env n Key) :
    Agreement (env.map putWork) (Bytecode.inputs env) := by
  refine ⟨putEnv_valid env,?_⟩
  rw [putEnv_eq]
  simp [Bytecode.inputs,Function.comp_def,Bytecode.putWork_eq,Windows.read_load]

theorem link_eq (e : Agreement xs ys) (c : Bytecode.Code n Key) :
    Option.Rel Related (link δ σ c xs) (Bytecode.link δ σ c ys) := by
  have jobs := (globals c.runtime).append e
  have inherited := Agreement.install c.helpers (Agreement.capture c.indices jobs)
  have same := Agreement.args jobs (Agreement.table δ σ inherited c.methods c.roots)
    σ.nominal c.requires
  unfold link Bytecode.link
  dsimp only
  rcases options same with ⟨a,b⟩ | ⟨_,_,a,b,inputs⟩ <;> rw [a,b]
  · exact .none
  ·
    refine .some ⟨⟨.code inputs.1,.empty⟩,?_⟩
    have eq := (Agreement.code c.body inputs).2
    simp [State.read,Storage.Stack.empty_eq,Bytecode.State.tree,Windows.State.read,
      Windows.active,Windows.saved,Windows.attach,eq]

theorem run_eq (Δ : Certified.Declarations n Key α) (code : Bytecode.Code n Key)
    (env : Certified.Env n Key) :
    Option.Rel Related (run Δ code σ env) (Bytecode.run Δ code σ env) :=
  link_eq Δ.dictionaries σ (external env) code

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
