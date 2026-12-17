import Yulang.ArrowGroups
import Yulang.QualifiedJudgmentMethods

/-!
Dictionary linking for the object machine. The same closure of goals,
order, visibility, substitutions and method types as in §6 are used.
An entry is a closed job for the actual method program, with the child
jobs before its lexical support. The table shares these jobs. Looking up
a job in the object machine may evaluate the pure method again. No claim
about identity or sharing of *results* across evaluations is needed.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Link

open DictionaryParameters
open Roles (Goal Impl Subst argsSize candidates Matches)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedJudgment (Bindings arguments Agrees)
open RecursiveExecution (Ctx pureType)
open OperationPackets (Protocol Interface)

variable {n : Nat} {Key Atom α : Type}

abbrev Bodies (n : Nat) (Key Atom : Type) := Impl → Option (Program n Key Atom)
abbrev Jobs (n : Nat) (Key Atom : Type) := List (Job n Key Atom)
abbrev Table (n : Nat) (Key Atom : Type) := Goal → Option (Job n Key Atom)

structure Code (n : Nat) (Key Atom : Type) where
  requires : List Goal
  methods : Bodies n Key Atom
  client : Program n Key Atom

variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

def args (cache : Table n Key Atom) (θ : Subst) (env : Jobs n Key Atom) :
    List Goal → Option (Jobs n Key Atom)
  | [] => some env
  | q :: qs => do
    let entry ← cache (q.subst θ)
    return entry :: (← args cache θ env qs)

variable (methods : Bodies n Key Atom) (support : Jobs n Key Atom)

def entry (cache : Table n Key Atom) (g : Goal) : Option (Job n Key Atom) :=
  match candidates (scope δ σ).cores g with
  | [i] => do
    let body ← methods i
    let env ← args cache (premises i g) support i.constraints
    return .code body env
  | _ => none

private def build : List Goal → Table n Key Atom
  | [] => fun _ => none
  | g :: gs =>
    let rest := build gs
    let head := entry δ σ methods support rest g
    fun q => if g = q then head else rest q

def table (roots : List Goal) : Table n Key Atom :=
  build δ σ methods support ((closure δ σ roots).mergeSort before)

def start (src : Code n Key Atom) (helpers env : Jobs n Key Atom) : Option (Job n Key Atom) :=
  let cache := table δ σ src.methods helpers src.requires
  (args cache σ.nominal env src.requires).map (.code src.client)

private theorem args_eq {left right : Table n Key Atom} {θ : Subst}
    (qs : List Goal) (agree : ∀ q ∈ qs, left (q.subst θ) = right (q.subst θ)) :
    args left θ support qs = args right θ support qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [args, args, agree q (.head _), ih (fun x hx => agree x (.tail _ hx))]

private theorem build_eq (gs : List Goal) (ordered : gs.Pairwise (fun a b => before a b = true))
    (closed : Closed δ σ gs) (g : Goal) (mem : g ∈ gs) :
    build δ σ methods support gs g =
      entry δ σ methods support (build δ σ methods support gs) g := by
  induction gs with
  | nil => contradiction
  | cons h rest ih =>
    obtain ⟨largest, sorted⟩ := List.pairwise_cons.mp ordered
    have earlier (q) (m : q ∈ h :: rest) (c) (child : c ∈ children δ σ q) :
        c ∈ rest ∧ h ≠ c := by
      have le : argsSize q.args ≤ argsSize h.args :=
        (List.mem_cons.mp m).elim (fun eq => eq ▸ Nat.le_refl _)
          (fun hit => of_decide_eq_true (largest _ hit))
      have lt := Nat.lt_of_lt_of_le (smaller δ σ q c child) le
      have ne : h ≠ c := by intro eq; subst c; exact Nat.lt_irrefl _ lt
      exact ⟨(List.mem_cons.mp (closed q m c child)).resolve_left (Ne.symm ne), ne⟩
    have same : entry δ σ methods support (build δ σ methods support (h :: rest)) g =
        entry δ σ methods support (build δ σ methods support rest) g := by
      unfold entry
      split
      · rename_i i hit
        have eq := args_eq (left := build δ σ methods support (h :: rest))
          (right := build δ σ methods support rest) (θ := premises i g) support i.constraints
          (fun q m => by
            have child : q.subst (premises i g) ∈ children δ σ g := by
              unfold children
              rw [hit]
              exact List.mem_map_of_mem m
            simp only [build, ite_eq_right (earlier g mem _ child).2])
        rw [eq]
      · rfl
    rw [same]
    simp only [build]
    split
    · subst g; rfl
    · rename_i ne
      exact ih sorted (fun q m c hc => (earlier q (.tail _ m) c hc).1)
        ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

/-- Every reachable entry is assembled from the very same final table. -/
theorem table_eq {roots : List Goal} {g : Goal} (reach : Reachable δ σ roots g) :
    table δ σ methods support roots g =
      entry δ σ methods support (table δ σ methods support roots) g := by
  have order := List.pairwise_mergeSort (le := before)
    (by simp only [before, decide_eq_true_eq]; intro a b c h e; exact Nat.le_trans e h)
    (by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _)
    (closure δ σ roots)
  apply build_eq δ σ methods support _ order
  · intro q m c child
    exact List.mem_mergeSort.mpr (closure_closed δ σ roots q (List.mem_mergeSort.mp m) c child)
  · exact List.mem_mergeSort.mpr ((closure_exact δ σ roots g).mpr reach)

variable [DecidableEq Key] (M : Machine n Key Atom) (api : Interface n Key Atom)

def Inputs (bs : Bindings n Key) (env : Jobs n Key Atom) :=
  ∀ k, Supplies M api k bs env

def Outer (p : Protocol Key Atom α) (θ : Subst) (ctx : Ctx n Key (Nat ⊕ α))
    (env : Jobs n Key Atom) :=
  ∃ bs, Agrees δ σ p θ ctx bs ∧ Inputs M (p.eval σ.outer) bs env

def Ready (cache : Table n Key Atom) (g : Goal) :=
  ∃ x, cache g = some x ∧ Typed M api (pureType (methodType δ σ g)) x

/-- Use exactly the caller's instantiated goals, including duplicates. -/
theorem supply {cache : Table n Key Atom} {θ : Subst} {env : Jobs n Key Atom}
    {bs : Bindings n Key} (qs : List Goal) (tail : Inputs M api bs env)
    (ready : ∀ q ∈ qs, Ready δ σ M api cache (q.subst θ)) :
    ∃ actual, args cache θ env qs = some actual ∧
      Inputs M api (arguments δ σ θ qs bs) actual := by
  induction qs with
  | nil => exact ⟨env,rfl,tail⟩
  | cons q qs ih =>
    obtain ⟨x,found,good⟩ := ready q (.head _)
    obtain ⟨rest,loaded,ok⟩ := ih (fun t m => ready t (.tail _ m))
    exact ⟨x :: rest, by simp [args,found,loaded], fun k => (ok k).mono (good k)⟩

/-- The selected method is checked with its private captured helpers.
The application of this rule is proved separately for each front end. -/
def Methods (roots : List Goal) :=
  ∀ g, Reachable δ σ roots g →
    ∃ i, candidates (scope δ σ).cores g = [i] ∧
      ∃ body bs, methods i = some body ∧ Inputs M api bs support ∧
        ∀ env, Inputs M api (arguments δ σ (premises i g) i.constraints bs) env →
          Typed M api (pureType (methodType δ σ g)) (.code body env)

theorem linked {roots : List Goal} (ok : Methods δ σ methods support M api roots)
    (g : Goal) (reach : Reachable δ σ roots g) :
    Ready δ σ M api (table δ σ methods support roots) g := by
  obtain ⟨i,chosen,body,bs,found,captured,run⟩ := ok g reach
  have childrenReady (q) (mem : q ∈ i.constraints) :
      Ready δ σ M api (table δ σ methods support roots) (q.subst (premises i g)) := by
    have child : q.subst (premises i g) ∈ children δ σ g := by
      unfold children
      rw [chosen]
      exact List.mem_map_of_mem mem
    exact linked ok _ (.child reach child)
  obtain ⟨env,actual,typed⟩ := supply δ σ M api i.constraints captured childrenReady
  refine ⟨.code body env,?_,run env typed⟩
  rw [table_eq δ σ methods support reach]
  simp [entry,chosen,found,actual]
termination_by argsSize g.args
decreasing_by exact smaller δ σ g _ child

/-- Success of the link and progress after every finite sequence of
internal steps and arbitrary well-typed responses. -/
def Runs (c : CoreComp n Key) (run : Option (Job n Key Atom)) :=
  ∃ x, run = some x ∧ ∀ y, Walk M api x y → Typed M api c y

theorem launch {src : Code n Key Atom} {helpers env : Jobs n Key Atom}
    {bs : Bindings n Key} {c : CoreComp n Key}
    (ok : Methods δ σ src.methods helpers M api src.requires)
    (given : Inputs M api bs env)
    (client : ∀ actual, Inputs M api (arguments δ σ σ.nominal src.requires bs) actual →
      Typed M api c (.code src.client actual)) :
    Runs M api c (start δ σ src helpers env) := by
  obtain ⟨actual,found,typed⟩ := supply δ σ M api src.requires given
    (fun q mem => linked δ σ _ _ M api ok _ (.root q mem))
  exact ⟨_,by simp [start,found], fun _ path => path.preserve (client actual typed)⟩

end Yulang.UnifiedInference.ArrowPackets.Link
