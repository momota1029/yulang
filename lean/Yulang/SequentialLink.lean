import Yulang.SequentialPackets
import Yulang.AssuranceLimit

/-!
# Linking a sequential program without an unfolding bound

The dictionary table contains closed jobs instead of results. It is built
once in dependency order. Each job points to an original recursive code
body and the selected child jobs. The client and every reachable entry are
proved related to their actual finite cache entries at every depth.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Linked

open OperationalTyping (Env)
open FieldInference (Layout shapes)
open DictionaryParameters (Decls Assignment Catalog Cache layoutOf scope premises children
  closure before instantiate assign methodType supply Reachable ValidDecls)
open QualifiedExecution (Artifact Source scheme)
open QualifiedExecution.ProductPackets
open Roles (Goal Subst candidates argsSize)
open PartialEvaluation (Result)
open RecursiveExecution (Ctx pureType)
open InfiniteOperationalCorrespondence (CoreComp)
open Packets (Inputs Fallback load)
open TypedRun (Executes Supplies code_tracks)

variable {n : Nat} {Key Atom Leaf α : Type}

abbrev Jobs (n : Nat) (Key Atom : Type) (Γ : List Layout) := Env (Job n Key Atom) (shapes Γ)

abbrev Table (δ : Decls n Key Atom) := (g : Goal) → Option (Job n Key Atom (layoutOf δ g.role).shape)

section Linker
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)
  {Γ : List Layout}

def arguments (table : Table δ) (θ : Subst) (env : Jobs n Key Atom Γ) :
    (qs : List Goal) → Option (Jobs n Key Atom (DictionaryParameters.extend δ qs Γ))
  | [] => some env
  | q :: rest => do
    let first ← table (q.subst θ)
    let tail ← arguments table θ env rest
    return Env.cons first tail

def entry (methods : Catalog δ α) (helpers : Jobs n Key Atom Γ) (table : Table δ) (g : Goal) :
    Option (Job n Key Atom (layoutOf δ g.role).shape) :=
  match candidates (scope δ σ).cores g with
  | [i] => match methods i with
    | none => none
    | some e => do
      if where_ : Γ = e.layouts then
        if eq : e.body.layout = layoutOf δ g.role then
          let base := cast (congrArg (Jobs n Key Atom) where_) helpers
          let args ← arguments δ table (premises i g) base i.constraints
          return cast (congrArg (fun l : Layout => Job n Key Atom l.shape) eq)
            (.code e.body.code args.get)
        else none
      else none
  | _ => none

def build (methods : Catalog δ α) (helpers : Jobs n Key Atom Γ) : List Goal → Table δ
  | [] => fun _ => none
  | g :: gs =>
    let rest := build methods helpers gs
    let one := entry δ σ methods helpers rest g
    fun q => if eq : g = q then eq ▸ one else rest q

def link (roots : List Goal) (methods : Catalog δ α) (helpers : Jobs n Key Atom Γ) : Table δ :=
  build δ σ methods helpers ((closure δ σ roots).mergeSort before)

end Linker

section Relation
variable [DecidableEq Key] {δ : Decls n Key Atom} {σ : Assignment n Key α}
  {api : OperationPackets.Interface n Key Atom} {k : Nat} {Γ : List Layout}
  {table : Table δ} {cache : Cache δ}

def Entry (δ : Decls n Key Atom) (σ : Assignment n Key α) (api : OperationPackets.Interface n Key Atom)
    (table : Table δ) (cache : Cache δ) (k : Nat) (g : Goal) :=
  ∃ j t, table g = some j ∧ cache g = some t ∧ Executes k api (pureType (methodType δ σ g)) j t

theorem supplied {bs : QualifiedJudgment.Bindings n Key} {θ : Subst}
    {env : Jobs n Key Atom Γ} {vals : Env (Result n Key Atom) (shapes Γ)}
    (base : Supplies k api bs env.get vals)
    (qs : List Goal) (all : ∀ q ∈ qs, Entry δ σ api table cache k (q.subst θ)) :
    ∃ args actual, arguments δ table θ env qs = some args ∧
      supply δ cache θ vals qs = some actual ∧
      Supplies k api (QualifiedJudgment.arguments δ σ θ qs bs) args.get actual := by
  induction qs with
  | nil => exact ⟨env, vals, rfl, rfl, base⟩
  | cons q rest ih =>
    obtain ⟨j, t, left, right, ok⟩ := all q (.head _)
    obtain ⟨args, actual, jobs, pe, sat⟩ := ih (fun c hc => all c (.tail _ hc))
    refine ⟨Env.cons j args, Env.cons t actual, ?_, ?_, sat.mono _ ok⟩
    · simp [arguments, left, jobs]; rfl
    · simp [supply, right, pe]; rfl
end Relation

/-- Certification follows the same structurally decreasing child edges
as the actual table construction. The semantic cache in the conclusion
is fixed throughout this induction. -/
theorem link_valid [DecidableEq Key] {δ : Decls n Key Atom} {σ : Assignment n Key α}
    {api : OperationPackets.Interface n Key Atom} {k : Nat} {Γ : List Layout}
    {cache : Cache δ} {roots : List Goal} {methods : Catalog δ α} {helpers : Jobs n Key Atom Γ}
    (step : ∀ table g, Reachable δ σ roots g →
      (∀ child ∈ children δ σ g, Entry δ σ api table cache k child) →
      ∃ j t, entry δ σ methods helpers table g = some j ∧ cache g = some t ∧
        Executes k api (pureType (methodType δ σ g)) j t)
    (g : Goal) (reach : Reachable δ σ roots g) :
    Entry δ σ api (link δ σ roots methods helpers) cache k g := by
  let all := (closure δ σ roots).mergeSort before
  have ordered : all.Pairwise (fun a b => before a b = true) :=
    List.pairwise_mergeSort (le := before)
      (by simp only [before, decide_eq_true_eq]; intro a b c h e; exact Nat.le_trans e h)
      (by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _)
      (closure δ σ roots)
  have closed : DictionaryParameters.Closed δ σ all :=
    fun q h c m => List.mem_mergeSort.mpr
      (DictionaryParameters.closure_closed δ σ roots q (List.mem_mergeSort.mp h) c m)
  have reachable : ∀ q ∈ all, Reachable δ σ roots q :=
    fun q h => (DictionaryParameters.closure_exact δ σ roots q).mp (List.mem_mergeSort.mp h)
  have member : g ∈ all :=
    List.mem_mergeSort.mpr ((DictionaryParameters.closure_exact δ σ roots g).mpr reach)
  change Entry δ σ api (build δ σ methods helpers all) cache k g
  clear reach
  clear_value all
  induction all generalizing g with
  | nil => cases member
  | cons head gs ih =>
    obtain ⟨larger, sorted⟩ := List.pairwise_cons.mp ordered
    have earlier (q) (m : q ∈ head :: gs) (le : argsSize q.args ≤ argsSize head.args)
        (c) (h : c ∈ children δ σ q) : c ∈ gs := by
      have lt := Nat.lt_of_lt_of_le (DictionaryParameters.smaller δ σ q c h) le
      have ne : c ≠ head := by intro eq; subst c; exact Nat.lt_irrefl _ lt
      exact (List.mem_cons.mp (closed q m c h)).resolve_left ne
    have rest (q) (hq : q ∈ gs) := ih q sorted
      (fun y h => earlier y (.tail _ h) (of_decide_eq_true (larger y h)))
      (fun y h => reachable y (.tail _ h)) hq
    by_cases eq : head = g
    · subst g
      obtain ⟨j,t,found,cached,valid⟩ := step (build δ σ methods helpers gs) head
        (reachable _ (.head _)) (fun c h => rest c (earlier head (.head _) (Nat.le_refl _) c h))
      exact ⟨j,t,by simp [build,found],cached,valid⟩
    · obtain ⟨j,t,found,cached,valid⟩ := rest g ((List.mem_cons.mp member).resolve_left (Ne.symm eq))
      exact ⟨j,t,by simp [build,eq,found],cached,valid⟩

section Products
variable {δ : Decls n Key (Data Leaf)} {σ : Assignment n Key α} {Γ : List Layout}
  {sig : QualifiedExecution.ProductPackets.Signature Key α} {keys : List Key}
  {tag : Leaf → Inference.Base} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {c : CoreComp n Key} {helpers : QualifiedJudgment.Captures n Key} {k : Nat}

def adapters (bad : Fallback n Key Leaf α) (sig : QualifiedExecution.ProductPackets.Signature Key α)
    (keys : List Key) (env : Jobs n Key (Data Leaf) Γ) :
    Jobs n Key (Data Leaf) (layouts sig keys Γ) := ⟨load (Γ := Γ) bad env.get (slots sig keys)⟩

def run (bad : Fallback n Key Leaf α) (sig : QualifiedExecution.ProductPackets.Signature Key α)
    (keys : List Key) (δ : Decls n Key (Data Leaf)) (Γ : List Layout)
    (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α)
    (env : Jobs n Key (Data Leaf) Γ) : Option (Job n Key (Data Leaf) out.client.layout.shape) := do
  let table := link δ σ out.requires out.methods (adapters bad sig keys (Γ := []) Env.nil)
  let actual ← arguments δ table σ.nominal (adapters (Γ := Γ) bad sig keys env) out.requires
  return .code out.client.code actual.get

variable [DecidableEq Key]

theorem support (bad : Fallback n Key Leaf α)
    (cert : Assurance.Core δ sig keys tag Γ ctx src out σ c helpers) (θ : Subst) :
    Supplies k ((protocol tag sig).eval σ.outer) (helpers θ)
      (adapters (Γ := []) bad sig keys Env.nil).get (methodFrame sig keys tag).env := by
  obtain ⟨bs, related, ok⟩ := Packets.load_valid (Γ := []) (ctx := []) (k := k)
    (env := empty) (vals := Env.nil) tag sig σ.outer bad (slots sig keys)
    (assign δ σ θ ∘ Sum.inr) rfl ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩
  intro _ i ty mem
  exact ok i ty ((related _ _).mp ((cert.captures θ _ _).mpr mem))

private theorem cast_runs {i j : Layout} (same : i = j)
    {m : Job n Key (Data Leaf) i.shape} {t : Result n Key (Data Leaf) i.shape}
    {api : OperationPackets.Interface n Key (Data Leaf)} (h : Executes k api c m t) :
    Executes k api c (cast (congrArg (fun l : Layout => Job n Key (Data Leaf) l.shape) same) m)
      (cast (congrArg (fun l : Layout => Result n Key (Data Leaf) l.shape) same) t) := by
  cases same
  exact h

theorem method (bad : Fallback n Key Leaf α)
    (cert : Assurance.Core δ sig keys tag Γ ctx src out σ c helpers)
    (g : Goal) (reach : Reachable δ σ out.requires g) :
    Entry δ σ ((protocol tag sig).eval σ.outer)
      (link δ σ out.requires out.methods (adapters (Γ := []) bad sig keys Env.nil))
      (instantiate δ σ out.requires out.methods k) k g := by
  apply link_valid _ g reach
  intro table goal reachable earlier
  rw [cert.requires] at reachable
  obtain ⟨i, hit, body, compiled, _, entryOk, checked, valid, layout, actual⟩ :=
    cert.implementation reachable
  have role : i.role = goal.role := (Roles.mem_candidates.mp
    (show i ∈ candidates (scope δ σ).cores goal from by rw [hit]; exact .head _)).2.1
  rw [role, ← layout] at valid
  have childrenOk (q : Goal) (hq : q ∈ i.constraints) :=
    earlier (q.subst (premises i goal)) (by
      unfold children
      rw [hit]
      exact List.mem_map_of_mem hq)
  obtain ⟨jobs, vals, wired, pe, sat⟩ := supplied
    (env := adapters (Γ := []) bad sig keys Env.nil) (Γ := layouts sig keys [])
    (vals := (methodFrame sig keys tag).env) (support bad cert (premises i goal))
    i.constraints childrenOk
  obtain ⟨args, given, saved, _⟩ := actual k
  cases Option.some.inj (given.symm.trans pe)
  have paired := cast_runs layout (code_tracks checked valid sat)
  refine ⟨_, _, ?_, saved, paired⟩
  unfold entry
  rw [hit]
  have same : layouts sig keys [] = (methodFrame sig keys tag (n := n)).layouts := rfl
  simp only [entryOk, dite_eq_left layout, dite_eq_left same]
  erw [wired]
  rfl

variable {env : Jobs n Key (Data Leaf) Γ} {vals : Registers n Key Leaf Γ}

theorem client (bad : Fallback n Key Leaf α)
    (cert : Assurance.Core δ sig keys tag Γ ctx src out σ c helpers)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (inputs : Inputs tag sig σ.outer (Γ := Γ) k ctx (assign δ σ σ.nominal ∘ Sum.inr) env.get vals) :
    ∃ j t, run bad sig keys δ Γ out σ env = some j ∧
      execute sig keys δ Γ out σ vals k = some t ∧
      Executes k ((protocol tag sig).eval σ.outer) c j t := by
  unfold compile QualifiedExecution.inferWith at ok
  obtain ⟨cat, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨body, checked, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  obtain ⟨bs, related, base⟩ := Packets.load_valid tag sig σ.outer bad (slots sig keys)
    (assign δ σ σ.nominal ∘ Sum.inr) rfl inputs
  obtain ⟨jobs, actual, wired, pe, sat⟩ := supplied (Γ := layouts sig keys Γ)
    (env := adapters (Γ := Γ) bad sig keys env)
    (vals := QualifiedExecution.ProductPackets.install (Γ := Γ) vals (slots sig keys)) base
    src.requires (fun q mem => method bad cert _ (.root q mem))
  have paired := code_tracks checked (cert.client bs related).client sat
  refine ⟨_, _, ?_, ?_, paired⟩
  · simp only [run, wired]
    rfl
  · simp only [execute, QualifiedExecution.run, pe]
    rfl

/-- Choose the linked machine exactly once. The environment may vary
across approximations as long as each one describes these same jobs. -/
theorem execute_all (bad : Fallback n Key Leaf α) {vals : Nat → Registers n Key Leaf Γ}
    (cert : Assurance.Core δ sig keys tag Γ ctx src out σ c helpers)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (inputs : ∀ k, Inputs tag sig σ.outer (Γ := Γ) k ctx
      (assign δ σ σ.nominal ∘ Sum.inr) env.get (vals k)) :
    ∃ j, run bad sig keys δ Γ out σ env = some j ∧
      ∀ k, ∃ t, (∀ other, shared sig keys δ Γ out σ (vals k) other k = some t) ∧
        Executes k ((protocol tag sig).eval σ.outer) c j t := by
  obtain ⟨j, _, found, _, _⟩ := client bad cert ok (inputs 0)
  refine ⟨j, found, fun k => ?_⟩
  obtain ⟨x, t, eq, actual, tracks⟩ := client bad cert ok (inputs k)
  cases Option.some.inj (eq.symm.trans found)
  exact ⟨t, fun other => (shared_eq other k).trans actual, tracks⟩

end Products

section Observation
open OperationalTyping (Shape)
open RecursiveExecution (Replay Exchange Permitted)
open RecursiveExecution.Limit (Event Shows event)
open TypedRun (Reports)
open PartialEvaluation (stop)
variable [DecidableEq Key] {s : Shape} {api : OperationPackets.Interface n Key Atom}
  {c : CoreComp n Key} {j x : Job n Key Atom s} {seq : Nat → Result n Key Atom s}
  {log : List (Exchange n Key Atom)}

def Adequate (api : OperationPackets.Interface n Key Atom) (c : CoreComp n Key)
    (j : Job n Key Atom s) (seq : Nat → Result n Key Atom s) :=
  ∀ k, Executes k api c j (seq k)

/-- One common lower bound for the given path, not for every branch.
At an intermediate machine state the remaining result is still related
to the remaining trace at its full higher-order type. -/
theorem Adequate.walk (all : Adequate api c j seq) (steps : Walk j log x)
    (perm : Permitted api log) :
    ∃ i, ∀ k ≥ i, ∃ t, Replay (seq k) log t ∧ Executes k api c x t := by
  obtain ⟨i, path⟩ := steps.bounded
  exact ⟨i, fun k hk => (all k).path (path k hk) perm⟩

theorem Adequate.events (all : Adequate api c j seq) (perm : Permitted api log)
    (k : Nat) (e : Option (Event n Key Atom s)) :
    (∃ t, Replay (seq k) log t ∧ event t = e) ↔ ∃ x, Path k j log x ∧ Reports k x e :=
  TypedRun.event_iff (all k) perm

theorem Adequate.cut_iff (all : Adequate api c j seq) (perm : Permitted api log) (k : Nat) :
    Replay (seq k) log stop ↔
      ∃ x, Path k j log x ∧ ∃ after, next x = .step (.unfoldAt k) after := by
  rw [← show (∃ t, Replay (seq k) log t ∧ event t = none) ↔
      ∃ x, Path k j log x ∧ ∃ after, next x = .step (.unfoldAt k) after from all.events perm k none]
  refine ⟨fun seen => ⟨stop, seen, rfl⟩, ?_⟩
  rintro ⟨t, seen, eq⟩
  cases t with
  | pure o => cases o with
    | none => exact seen
    | some => cases eq
  | request => cases eq

theorem Adequate.infinite_after (all : Adequate api c j seq)
    (steps : Walk j log x) (perm : Permitted api log) :
    Infinite x ↔ ∃ i, ∀ k ≥ i, Replay (seq k) log stop := by
  obtain ⟨i, rest⟩ := all.walk steps perm
  constructor
  · intro inf
    refine ⟨i, fun k hk => ?_⟩
    obtain ⟨t, seen, ok⟩ := rest k hk
    rw [← ok.stop_of_infinite inf]
    exact seen
  · rintro ⟨l, cuts⟩
    apply TypedRun.infinite_of_cuts (σ := api) (c := c)
    refine ⟨max i l, fun k hk => ?_⟩
    obtain ⟨t, seen, ok⟩ := rest k (by omega)
    have eq : t = stop :=
      (seen.project api []).1.symm.trans ((cuts k (by omega)).project api []).1
    rw [← eq]
    exact ok

/-- At the root, a silent limit means arbitrarily many actual internal
steps. A visible limit is a value or signed request reached in finitely
many steps of a machine that never consults the bound. -/
theorem Adequate.shows_iff (all : Adequate api c j seq) (e : Option (Event n Key Atom s)) :
    Shows seq e ↔ match e with
      | none => Infinite j
      | some ev => ∃ x, Walk j [] x ∧ Reports 0 x (some ev) := by
  cases e with
  | none => exact (TypedRun.infinite_iff all).symm
  | some ev =>
    have eq (k : Nat) (x : Job n Key Atom s) : Reports k x (some ev) = Reports 0 x (some ev) := by
      cases ev <;> rfl
    have allowed : Permitted api [] := by simp [Permitted]
    constructor
    · rintro ⟨k, seen⟩
      obtain ⟨x, path, found⟩ := (all.events allowed k (some ev)).mp ⟨_, .done, seen⟩
      exact ⟨x, path.walk, eq k x ▸ found⟩
    · rintro ⟨x, walk, found⟩
      obtain ⟨k, path⟩ := walk.bounded
      obtain ⟨_, seen, eventAt⟩ := (all.events allowed k (some ev)).mpr
        ⟨x, path k (Nat.le_refl _), by rw [eq]; exact found⟩
      exact ⟨k, (congrArg event (show seq k = _ from (seen.project api []).1)).trans eventAt⟩
end Observation

section Assurance
open Assurance (Observations)
variable [DecidableEq Key] {δ : Decls n Key (Data Leaf)} {σ : Assignment n Key α}
  {Γ : List Layout} {sig : QualifiedExecution.ProductPackets.Signature Key α}
  {keys : List Key} {tag : Leaf → Inference.Base} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {c : CoreComp n Key} {vals : Registers n Key Leaf Γ}

/-- All reachable methods are closed even if the client has host
inputs. The table of jobs needs neither an unfolding bound nor a choice
of the unrelated roots sharing the cache. -/
def Methods (δ : Decls n Key (Data Leaf)) (sig : QualifiedExecution.ProductPackets.Signature Key α)
    (keys : List Key) (tag : Leaf → Inference.Base) {Γ : List Layout}
    (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α) :=
  ∀ g, Reachable δ σ out.requires g →
    ∃ seq, (∀ other k, instantiate δ σ (other ++ out.requires) out.methods k g = some (seq k)) ∧
      ∀ bad : Fallback n Key Leaf α, ∃ j,
        link δ σ out.requires out.methods (adapters (Γ := []) bad sig keys Env.nil) g = some j ∧
        Adequate ((protocol tag sig).eval σ.outer) (pureType (methodType δ σ g)) j seq

theorem methods {helpers}
    (cert : Assurance.Core δ sig keys tag Γ ctx src out σ c helpers) :
    Methods δ sig keys tag (Γ := Γ) out σ := by
  intro g reachable
  have reach : Reachable δ σ src.requires g := cert.requires ▸ reachable
  let lookup := fun k => instantiate δ σ out.requires out.methods k g
  have existsAt (k : Nat) : (lookup k).isSome := by
    obtain ⟨_, hit, _⟩ := (cert.cache k g reach).1
    exact Option.isSome_iff_exists.mpr ⟨_, hit⟩
  let seq := fun k => (lookup k).get (existsAt k)
  have cached (k : Nat) : lookup k = some (seq k) :=
    Option.eq_some_of_isSome (existsAt k)
  refine ⟨seq, fun other k =>
    ((cert.shared other k).2.2 g reach).1.trans (cached k), fun bad => ?_⟩
  obtain ⟨j, _, hit, _, _⟩ := method (k := 0) bad cert g reachable
  refine ⟨j, hit, fun k => ?_⟩
  obtain ⟨x, v, actual, saved, valid⟩ := method (k := k) bad cert g reachable
  cases Option.some.inj (actual.symm.trans hit)
  cases Option.some.inj (saved.symm.trans (cached k))
  exact valid

/-- No new hypothesis on hosts is imposed by this theorem. Their
methods already have a sequential execution. The client also has one
whenever the host slots are realized by machine jobs. The latter
condition is discharged below for every closed client. -/
theorem sound (valid : ValidDecls δ) (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ vals) :
    Assurance.SafePrefix δ sig keys tag Γ ctx src out σ vals c ∧
    Methods δ sig keys tag (Γ := Γ) out σ ∧
    ∃ seq, Observations δ sig keys tag Γ out σ vals c seq ∧
      ∀ (jobs : Jobs n Key (Data Leaf) Γ),
        (∀ k, Inputs tag sig σ.outer (Γ := Γ) k ctx (assign δ σ σ.nominal ∘ Sum.inr) jobs.get vals) →
        ∀ bad, ∃ j, run bad sig keys δ Γ out σ jobs = some j ∧
          Adequate ((protocol tag sig).eval σ.outer) c j seq := by
  obtain ⟨safe, seq, obs⟩ := Assurance.observations valid ok typed inputs
  obtain ⟨helpers, cert⟩ := safe.core
  refine ⟨safe, methods cert, seq, obs, fun jobs provided bad => ?_⟩
  obtain ⟨j, found, each⟩ := execute_all (vals := fun _ => vals) bad cert ok provided
  refine ⟨j, found, fun k => ?_⟩
  obtain ⟨t, same, runs⟩ := each k
  rw [← Option.some.inj ((same []).symm.trans (obs.linked [] k))]
  exact runs

/-- The four §6 premises. No extra argument about the closure of
methods, the semantics of an adapter, or the absence of external cuts. -/
theorem closed {out : Artifact δ (layouts sig keys []) α}
    {cut : Nat} {s : QualifiedExecution.Scheme n Key α}
    (valid : ValidDecls δ) (ok : Assurance.build δ sig keys tag cut [] ctx src = some (out,s))
    (typed : QualifiedExecution.Instance δ s σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) [] ctx σ Env.nil) :
    Assurance.SafePrefix δ sig keys tag [] ctx src out σ Env.nil c ∧
    Methods δ sig keys tag (Γ := []) out σ ∧
    ∃ seq, Observations δ sig keys tag [] out σ Env.nil c seq ∧
      (∀ d, RecursiveExecution.Limit.Safe ((protocol tag sig).eval σ.outer) c d seq) ∧
      ∀ bad, ∃ j, run bad sig keys δ [] out σ Env.nil = some j ∧
        Adequate ((protocol tag sig).eval σ.outer) c j seq := by
  have member := (Assurance.instance_iff ok).mp typed
  rw [Assurance.algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨safe, closedMethods, seq, obs, runs⟩ := sound valid checked member inputs
  refine ⟨safe, closedMethods, seq, obs, (obs.limits (fun i => nomatch i)).safe, runs Env.nil ?_⟩
  obtain ⟨bs, related, _⟩ := inputs
  exact fun _ => ⟨bs, related, fun i => nomatch i⟩
end Assurance

end Yulang.UnifiedInference.SequentialExecution.Linked
