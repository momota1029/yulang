import Yulang.WindowArrowSimulation
import Yulang.ArrowAssurance

/-!
# Construct the shared graph directly in the fast representation

Mapping `load` over a finished client would recursively visit every copy
of every nested method environment. Instead, link jobs over the same
ordered closure of goals, once per goal. A lookup reuses the child work,
and helper installation extends the previous environment by one cons.
Equality with loading finished jobs is the theorem, not the algorithm.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Shared

open DictionaryParameters
open Roles (Goal Subst argsSize candidates)
open Link (Bodies Jobs)
open Session (Call)

variable {n : Nat} {Key Atom α : Type}

abbrev Env (n : Nat) (Key Atom : Type) := List (Work n Key Atom)
abbrev Cache (n : Nat) (Key Atom : Type) := Goal → Option (Work n Key Atom)

def install : Helpers.Programs n Key Atom → Env n Key Atom → Env n Key Atom
  | [], env => env
  | h :: hs, env => install hs (.code h env :: env)

theorem install_eq (hs : Helpers.Programs n Key Atom) (env : Jobs n Key Atom) :
    install hs (env.map load) = (Helpers.install hs env).map load := by
  induction hs generalizing env with
  | nil => rfl
  | cons h hs ih =>
    rw [install, Helpers.install, ← ih, List.map_cons, load]

def captured (src : Assurance.Source n Key Atom α) (env : Jobs n Key Atom) : Env n Key Atom :=
  install src.helpers ((Capture.jobs env src.indices).map load)

theorem captured_eq (src : Assurance.Source n Key Atom α) (env : Jobs n Key Atom) :
    captured src env = (Assurance.captured src env).map load := install_eq _ _

def args (cache : Cache n Key Atom) (θ : Subst) (env : Env n Key Atom) :
    List Goal → Option (Env n Key Atom)
  | [] => some env
  | q :: qs => do
    let x ← cache (q.subst θ)
    return x :: (← args cache θ env qs)

theorem args_eq {fast : Cache n Key Atom} {slow : Link.Table n Key Atom}
    (θ : Subst) (env : Jobs n Key Atom) (qs : List Goal)
    (same : ∀ q ∈ qs, fast (q.subst θ) = (slow (q.subst θ)).map load) :
    args fast θ (env.map load) qs = (Link.args slow θ env qs).map (List.map load) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [args, Link.args, same q (.head _), ih fun g m => same g (.tail _ m)]
    cases slow (q.subst θ) <;> cases Link.args slow θ env qs <;> rfl

variable (δ : Decls n Key Atom) (σ : Assignment n Key α) (bodies : Bodies n Key Atom)

def entry (helpers : Env n Key Atom) (cache : Cache n Key Atom) (g : Goal) :
    Option (Work n Key Atom) :=
  match candidates (scope δ σ).cores g with
  | [i] => do
    let body ← bodies i
    let env ← args cache (premises i g) helpers i.constraints
    return .code body env
  | _ => none

theorem entry_eq (helpers : Jobs n Key Atom)
    {fast : Cache n Key Atom} {slow : Link.Table n Key Atom} (g : Goal)
    (same : ∀ child ∈ children δ σ g, fast child = (slow child).map load) :
    entry δ σ bodies (helpers.map load) fast g =
      (Link.entry δ σ bodies helpers slow g).map load := by
  unfold entry Link.entry
  cases chosen : candidates (scope δ σ).cores g with
  | nil => rfl
  | cons i more =>
    cases more with
    | cons => rfl
    | nil =>
      dsimp only
      rw [args_eq (slow := slow) (premises i g) helpers i.constraints (by
        intro q hit
        apply same
        unfold children
        rw [chosen]
        exact List.mem_map_of_mem hit)]
      cases bodies i <;> cases Link.args slow (premises i g) helpers i.constraints <;>
        simp [load]

private def build (helpers : Env n Key Atom) : List Goal → Cache n Key Atom
  | [] => fun _ => none
  | g :: gs =>
    let rest := build helpers gs
    let head := entry δ σ bodies helpers rest g
    fun q => if g = q then head else rest q

def table (helpers : Env n Key Atom) (roots : List Goal) : Cache n Key Atom :=
  build δ σ bodies helpers ((closure δ σ roots).mergeSort before)

private theorem build_exact (helpers : Jobs n Key Atom) (roots gs : List Goal)
    (order : gs.Pairwise (fun a b => before a b = true))
    (present : ∀ g ∈ gs, Reachable δ σ roots g)
    (closed : Closed δ σ gs) (g : Goal) (mem : g ∈ gs) :
    build δ σ bodies (helpers.map load) gs g =
      (Link.table δ σ bodies helpers roots g).map load := by
  induction gs generalizing g with
  | nil => contradiction
  | cons h gs ih =>
    obtain ⟨largest,sorted⟩ := List.pairwise_cons.mp order
    have inTail (q) (m : q ∈ h :: gs) (c) (hit : c ∈ children δ σ q) : c ∈ gs := by
      have le : argsSize q.args ≤ argsSize h.args :=
        (List.mem_cons.mp m).elim (fun eq => eq ▸ Nat.le_refl _)
          (fun here => of_decide_eq_true (largest _ here))
      have lt := Nat.lt_of_lt_of_le (smaller δ σ q c hit) le
      exact (List.mem_cons.mp (closed q m c hit)).resolve_left
        (fun eq => Nat.lt_irrefl _ (eq ▸ lt))
    specialize ih sorted (fun q hit => present q (.tail _ hit))
      (fun q hit => inTail q (.tail _ hit))
    simp only [build]
    split
    · subst g
      rw [Link.table_eq δ σ bodies helpers (present h (.head _))]
      exact entry_eq δ σ bodies helpers h
        (fun q hit => ih q (inTail h (.head _) q hit))
    · rename_i ne
      exact ih g ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

/-- Preserve success and failure at every node of the entire graph,
including the dependencies of a failed method. -/
theorem table_eq (helpers : Jobs n Key Atom) (roots : List Goal) (g : Goal)
    (reach : Reachable δ σ roots g) :
    table δ σ bodies (helpers.map load) roots g =
      (Link.table δ σ bodies helpers roots g).map load := by
  apply build_exact
  · exact List.pairwise_mergeSort (le := before)
      (by simp only [before, decide_eq_true_eq]; intro a b c h e; exact Nat.le_trans e h)
      (by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _)
      _
  · exact fun q m => (closure_exact δ σ roots q).mp (List.mem_mergeSort.mp m)
  · intro q m c hit
    exact List.mem_mergeSort.mpr (closure_closed δ σ roots q (List.mem_mergeSort.mp m) c hit)
  · exact List.mem_mergeSort.mpr ((closure_exact δ σ roots g).mpr reach)

def joint (helpers : Env n Key Atom) (calls : List (Call n Key Atom α)) :=
  table δ σ bodies helpers (calls.flatMap (fun x => x.query.requires))

def launch (cache : Cache n Key Atom) (x : Call n Key Atom α) :
    Option (State n Key Atom) :=
  (args cache σ.nominal (x.env.map load) x.query.requires).map fun env =>
    ⟨.code x.query.body env,[]⟩

def batch (helpers : Env n Key Atom) (calls : List (Call n Key Atom α)) :=
  let cache := joint δ σ bodies helpers calls
  calls.map (launch σ cache)

theorem joint_eq (helpers : Jobs n Key Atom) {calls : List (Call n Key Atom α)}
    {x : Call n Key Atom α} (mem : x ∈ calls) {g : Goal}
    (reach : Reachable δ σ x.query.requires g) :
    joint δ σ bodies (helpers.map load) calls g =
      (Session.joint δ σ bodies helpers calls g).map load := by
  apply table_eq
  induction reach with
  | root q m => exact .root _ (List.mem_flatMap.mpr ⟨x,mem,m⟩)
  | child _ hit ih => exact .child ih hit

theorem launch_eq (helpers : Jobs n Key Atom) {calls : List (Call n Key Atom α)}
    {x : Call n Key Atom α} (mem : x ∈ calls) :
    launch σ (joint δ σ bodies (helpers.map load) calls) x =
      (Session.launch σ (Session.joint δ σ bodies helpers calls) x).map start := by
  unfold launch Session.launch
  rw [args_eq σ.nominal x.env x.query.requires
    (fun q m => joint_eq δ σ bodies helpers mem (.root q m))]
  cases Link.args (Session.joint δ σ bodies helpers calls) σ.nominal x.env x.query.requires <;>
    simp [start, load]

/-- One equality for the whole list. No assumption about siblings or
dictionary resolution, and no removal of failed positions. -/
theorem batch_eq (helpers : Jobs n Key Atom) (calls : List (Call n Key Atom α)) :
    batch δ σ bodies (helpers.map load) calls =
      (Session.run δ σ bodies helpers calls).map (Option.map start) := by
  simp only [batch, Session.run, List.map_map]
  exact List.map_congr_left (fun _ mem => launch_eq δ σ bodies helpers mem)

theorem independent (helpers : Jobs n Key Atom) (calls : List (Call n Key Atom α)) :
    batch δ σ bodies (helpers.map load) calls =
      calls.map (fun x =>
        (Link.start δ σ (x.query.code bodies) helpers x.env).map start) := by
  rw [batch_eq, Session.run_eq, List.map_map]
  rfl

def run (src : Assurance.Source n Key Atom α) (env : Jobs n Key Atom)
    (left right : List (Call n Key Atom α)) :=
  (batch δ σ src.methods (captured src env) (Assurance.calls src env left right))[left.length]?.join

theorem run_eq (src : Assurance.Source n Key Atom α) (env : Jobs n Key Atom)
    (left right : List (Call n Key Atom α)) :
    run δ σ src env left right =
      (Assurance.run δ src σ env left right).map start := by
  rw [run, captured_eq, batch_eq, List.getElem?_map]
  simp only [Assurance.run, Assurance.calls]
  cases (Session.run δ σ src.methods (Assurance.captured src env)
    (left ++ (⟨Assurance.query src,env⟩ :: right)))[left.length]? <;> rfl

theorem failed_iff (src : Assurance.Source n Key Atom α) (env : Jobs n Key Atom)
    (left right : List (Call n Key Atom α)) :
    run δ σ src env left right = none ↔
      Link.start δ σ ((Assurance.query src).code src.methods)
        (Assurance.captured src env) env = none := by
  simp [run_eq, Assurance.run_eq]

end Yulang.UnifiedInference.ArrowPackets.Windows.Shared
