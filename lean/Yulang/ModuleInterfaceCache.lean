import Yulang.ModuleIncremental

/-!
# Reuse based on unchanged dependency interfaces

This executable refinement checks the actual old/new source keys and ordered
dependency artifacts. It can stop recompilation at an unchanged interface,
even when a dependency's source was changed. Equality is decidable equality of
the complete stored artifact, not an assumed semantic type-equivalence oracle.
As in `ModuleIncremental`, outputs may include errors and dictionary metadata.
-/

namespace Yulang.ModuleInterfaceCache

open ModuleIncremental

universe u v
variable {Source : Type u} {Interface : Type v}
  [DecidableEq Source] [DecidableEq Interface]

def rebuild (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) :
    (n : Nat) → (Fin n → Interface) → (Fin n → Interface) × List Nat
  | 0, _ => (Fin.elim0, [])
  | n + 1, cached =>
      let previous := rebuild compile before after oldDependencies newDependencies n
        (fun i => cached i.castSucc)
      let arguments := (newDependencies n).map previous.1
      if before n = after n ∧
          (oldDependencies n).map (fun i => cached i.castSucc) = arguments then
        (Fin.lastCases (cached (Fin.last n)) previous.1, previous.2)
      else
        (Fin.lastCases (compile (after n) arguments) previous.1, previous.2 ++ [n])

/-- No caller-supplied dirty set, successful compilation or solver solution
is required. The original cache is an actual old complete build. -/
theorem rebuild_exact (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) (n : Nat) :
    (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).1 = build compile after newDependencies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [rebuild, build, Fin.lastCases_castSucc]
      split
      · rename_i same
        simp only [ih] at same ⊢
        simp only [Fin.lastCases_last, same.1, same.2]
      · simp only [ih]

theorem rebuild_valid_cache (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies)
    (n : Nat) (cached : Fin n → Interface)
    (valid : ∀ node, cached node = build compile before oldDependencies n node) :
    (rebuild compile before after oldDependencies newDependencies n cached).1 =
      build compile after newDependencies n := by
  have same : cached = build compile before oldDependencies n := funext valid
  rw [same]
  exact rebuild_exact compile before after oldDependencies newDependencies n

/-- The complete inputs actually read by one pure module compilation. -/
def sameInput (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) (node : Nat) : Bool :=
  decide (before node = after node ∧
    (oldDependencies node).map (build compile before oldDependencies node) =
      (newDependencies node).map (build compile after newDependencies node))

theorem rebuild_trace (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) (n : Nat) :
    (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).2 =
        (List.range n).filter (fun node => !sameInput compile before after oldDependencies newDependencies node) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [rebuild, build, Fin.lastCases_castSucc, rebuild_exact]
      split <;> simp_all [List.range_succ, List.filter_append, sameInput]
      by_cases sameSource : before n = after n <;> simp_all

theorem rebuild_called_iff (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies)
    (n node : Nat) :
    node ∈ (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).2 ↔
      node < n ∧ sameInput compile before after oldDependencies newDependencies node = false := by
  simp only [rebuild_trace, List.mem_filter, List.mem_range, Bool.not_eq_true']

theorem rebuild_calls_le (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) (n : Nat) :
    (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).2.length ≤ n := by
  rw [rebuild_trace]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem rebuild_calls_nodup (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies) (n : Nat) :
    (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).2.Nodup := by
  rw [rebuild_trace]
  exact List.Pairwise.filter _ List.nodup_range

theorem clean_same_input (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies)
    (changed : Nat → Bool)
    (keys : ∀ node, changed node = false →
      before node = after node ∧ oldDependencies node = newDependencies node)
    (node : Nat) (clean : dirty changed newDependencies (node + 1) (Fin.last node) = false) :
    sameInput compile before after oldDependencies newDependencies node = true := by
  simp only [dirty, Fin.lastCases_last, Bool.or_eq_false_iff, List.any_eq_false] at clean
  obtain ⟨sourceEqual, dependenciesEqual⟩ := keys node clean.1
  simp only [sameInput, decide_eq_true_eq]
  refine ⟨sourceEqual, ?_⟩
  rw [dependenciesEqual]
  apply List.map_congr_left
  intro dependency member
  exact clean_build_changed_graph compile before after oldDependencies newDependencies changed keys
    node dependency (by simpa using clean.2 dependency member)

/-- Interface checks can shrink the affected range, and never compile a
node outside the finite reverse dependency closure computed from changes. -/
theorem called_implies_affected (compile : Source → List Interface → Interface)
    (before after : Nat → Source) (oldDependencies newDependencies : Dependencies)
    (changed : Nat → Bool)
    (keys : ∀ node, changed node = false →
      before node = after node ∧ oldDependencies node = newDependencies node)
    (n node : Nat)
    (called : node ∈ (rebuild compile before after oldDependencies newDependencies n
      (build compile before oldDependencies n)).2) : Affected changed newDependencies node := by
  have different := (rebuild_called_iff compile before after oldDependencies newDependencies n node).mp called
  apply (dirty_exact changed newDependencies (node + 1) (Fin.last node)).mp
  cases marked : dirty changed newDependencies (node + 1) (Fin.last node) with
  | true => rfl
  | false =>
      have same := clean_same_input compile before after oldDependencies newDependencies changed keys node marked
      simp only [different.2] at same
      cases same

namespace Demand

/-!
A key denotes an entire closed declaration group with its defining
environment. A client may choose later reads after seeing earlier
interfaces, including searches for an absent method. Only a miss runs
`make`. No user initializer or effect belongs to `make`.
-/
variable {Key Value Answer : Type}

inductive Client (Key Value Answer : Type) where
  | done (answer : Answer)
  | read (key : Key) (next : Value → Client Key Value Answer)

def eager (make : Key → Value) : Client Key Value Answer → Answer
  | .done answer => answer
  | .read key next => eager make (next (make key))

abbrev Table (Key Value : Type) := Key → Option Value

def run [DecidableEq Key] (make : Key → Value) :
    Client Key Value Answer → Table Key Value → Answer × List Key
  | .done answer, _ => (answer, [])
  | .read key next, table =>
    match table key with
    | some value => run make (next value) table
    | none =>
      let value := make key
      let rest := run make (next value) (fun k => if k = key then some value else table k)
      (rest.1, key :: rest.2)

/-- Every adaptive client sees the eager result. A group is prepared
at most once per sequential run and never if it was already available. -/
theorem exact [DecidableEq Key] (make : Key → Value) (client : Client Key Value Answer)
    (table : Table Key Value) (valid : ∀ k v, table k = some v → v = make k) :
    (run make client table).1 = eager make client ∧
    (run make client table).2.Nodup ∧
    ∀ k ∈ (run make client table).2, table k = none := by
  induction client generalizing table with
  | done => simp [run, eager]
  | read key next ih =>
    simp only [run, eager]
    cases h : table key with
    | some value =>
      rw [valid key value h]
      exact ih (make key) table valid
    | none =>
      have rest := ih (make key) (fun k => if k = key then some (make key) else table k)
        (by
          intro k v eq
          split at eq
          · subst k
            exact (Option.some.inj eq).symm
          · exact valid k v eq)
      refine ⟨rest.1, List.nodup_cons.mpr ⟨?_, rest.2.1⟩, ?_⟩
      · intro mem
        simpa using rest.2.2 key mem
      · intro k mem
        rcases List.mem_cons.mp mem with same | later
        · exact same.symm ▸ h
        · have miss := rest.2.2 k later
          split at miss
          · contradiction
          · exact miss

-- A solver can suspend on an absent interface. Only reads actually
-- made on the old path are relevant, even for an adaptive search.
def misses (table : Table Key Value) : Client Key (Option Value) Answer → List Key
  | .done _ => []
  | .read key next =>
      match table key with
      | none => key :: misses table (next none)
      | some v => misses table (next (some v))

theorem unchanged_reads (before after : Table Key Value)
    (client : Client Key (Option Value) Answer)
    (published : ∀ k v, before k = some v → after k = some v)
    (absent : ∀ k ∈ misses before client, after k = none) :
    eager after client = eager before client := by
  induction client with
  | done => rfl
  | read key next ih =>
    cases h : before key with
    | none =>
      simp only [misses, h] at absent
      rw [eager, eager, h, absent key List.mem_cons_self]
      exact ih none fun k hk => absent k (List.mem_cons_of_mem _ hk)
    | some value =>
      simp only [misses, h] at absent
      rw [eager, eager, h, published key value h]
      exact ih (some value) absent

/-- Summary of failed reads during one attempt. A single key can
occur as both an optional candidate and a required dependency. -/
inductive Missing (Key : Type) where
  | clear
  | blocked (key : Key)
  | retry

def Missing.wait [DecidableEq Key] : Missing Key → Key → Missing Key
  | .clear, k => .blocked k
  | .blocked j, k => if k = j then .blocked j else .retry
  | .retry, _ => .retry

def Missing.asleep (after : Table Key Value) : Missing Key → Prop
  | .clear => True
  | .blocked k => after k = none
  | .retry => False

theorem fold_asleep [DecidableEq Key] (after : Table Key Value)
    (xs : List Key) (start : Missing Key) :
    Missing.asleep after (xs.foldl Missing.wait start) →
      Missing.asleep after start ∧ ∀ k ∈ xs, after k = none := by
  induction xs generalizing start with
  | nil => simp
  | cons k xs ih =>
    rw [List.foldl_cons]
    intro hrest
    have ⟨head, tail⟩ := ih _ hrest
    have step : Missing.asleep after start ∧ after k = none := by
      cases start with
      | clear => exact ⟨trivial, head⟩
      | retry => exact False.elim head
      | blocked j =>
        by_cases h : k = j
        · subst k
          simp only [Missing.wait, ↓reduceIte, Missing.asleep] at head
          exact ⟨head, head⟩
        · simp [Missing.wait, h, Missing.asleep] at head
    exact ⟨step.1, List.forall_mem_cons.mpr ⟨step.2, tail⟩⟩

/-- Within a fixed client, the compact guard suffices for adaptive
reads. This includes a negative answer with no missing input. -/
theorem sleeping_exact [DecidableEq Key] (before after : Table Key Value)
    (client : Client Key (Option Value) Answer)
    (published : ∀ k v, before k = some v → after k = some v)
    (guard : Missing.asleep after ((misses before client).foldl Missing.wait .clear)) :
    eager after client = eager before client :=
  unchanged_reads before after client published (fold_asleep after _ _ guard).2

-- The index can include private names and extra groups. The final
-- membership test remains a lookup in the original interface.
theorem candidate_search (keys : List Key) (candidate present : Key → Bool)
    (covers : ∀ k, present k = true → candidate k = true) :
    keys.any (fun k => candidate k && present k) = keys.any present := by
  have eq : (fun k => candidate k && present k) = present := by
    funext k
    cases h : present k with
    | false => simp
    | true => simp [covers k h]
  rw [eq]

-- An occurrence includes its path even when two subtrees share
-- storage. Only bracket delimiters change the context for later uses.
inductive Event (Key : Type) where
  | enterRow
  | leaveRow
  | node (occurrence : Key)

def sites (want : Key → Bool) : Nat → List (Event Key) → List (Key × Bool)
  | _, [] => []
  | depth, .enterRow :: rest => sites want (depth + 1) rest
  | depth, .leaveRow :: rest => sites want (depth - 1) rest
  | depth, .node k :: rest =>
    if want k then (k, decide (depth ≠ 0)) :: sites want depth rest
    else sites want depth rest

theorem selected_sites (want : Key → Bool) (depth : Nat) (events : List (Event Key)) :
    sites want depth events =
      (sites (fun _ => true) depth events).filter (fun site => want site.1) := by
  induction events generalizing depth with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | enterRow => exact ih (depth + 1)
    | leaveRow => exact ih (depth - 1)
    | node k => cases h : want k <;> simp [sites, h, ih]

end Demand

/-!
The editor keeps at most one successful declaration pass. An edit can
change the continuation (including all initializers), even on a hit.
The guard must compare *every* input to the pass. A result includes
pending declarations, source decisions and editor observations.
-/
namespace CheckedPrefix

variable {Input Result Tail Answer : Type}

structure Entry (Input Result : Type) where
  input : Input
  output : Result

def Valid (check : Input → Result) (cache : Option (Entry Input Result)) : Prop :=
  ∀ entry, cache = some entry → entry.output = check entry.input

def prepare (check : Input → Result) (matchesInput : Input → Input → Bool)
    (cache : Option (Entry Input Result)) (input : Input) : Result :=
  match cache with
  | some old => if matchesInput old.input input then old.output else check input
  | none => check input

def inspect (check : Input → Result) (matchesInput : Input → Input → Bool)
    (finish : Result → Tail → Option Answer) (cache : Option (Entry Input Result))
    (input : Input) (tail : Tail) : Option Answer × Option (Entry Input Result) :=
  let output := prepare check matchesInput cache input
  match finish output tail with
  | some answer => (some answer, some ⟨input, output⟩)
  | none => (none, cache)

theorem step (check : Input → Result) (matchesInput : Input → Input → Bool)
    (sound : ∀ a b, matchesInput a b → check a = check b)
    (finish : Result → Tail → Option Answer) (cache : Option (Entry Input Result))
    (valid : Valid check cache) (input : Input) (tail : Tail) :
    let update := inspect check matchesInput finish cache input tail
    update.1 = finish (check input) tail ∧ Valid check update.2 ∧
      (update.1 = none → update.2 = cache) := by
  have exactOutput : prepare check matchesInput cache input = check input := by
    unfold prepare
    cases cache with
    | none => rfl
    | some old =>
      simp only
      split
      · exact (valid old rfl).trans (sound _ _ ‹_›)
      · rfl
  simp only [inspect, exactOutput]
  cases finish (check input) tail with
  | none => exact ⟨rfl, valid, fun _ => rfl⟩
  | some answer =>
    refine ⟨rfl, ?_, by simp⟩
    intro entry h
    cases h
    rfl

/-- The layout collector can consume a prefix before the enclosing check
finishes. Only its own observations (including partial hints on an error)
cross back to the caller. No success assumption on either continuation. -/
def collect {Saved : Type} (check : Input → Result)
    (restore : Saved → Input → Option Result) (saved : Option Saved)
    (input : Input) (observe : Result → Answer) : Answer :=
  match saved.bind (fun s => restore s input) with
  | some r => observe r
  | none => observe (check input)

theorem collect_exact {Saved : Type} (check : Input → Result)
    (save : Result → Option Saved) (restore : Saved → Input → Option Result)
    (observe : Result → Answer)
    (faithful : ∀ x s r, save (check x) = some s → restore s x = some r →
      observe r = observe (check x))
    (input : Input) (retain : Bool) (finish : Result → Answer → Tail) :
    let headers := check input
    let saved := if retain then save headers else none
    finish headers (collect check restore saved input observe) =
      finish headers (observe headers) := by
  cases retain with
  | false => rfl
  | true =>
    cases h : save (check input) with
    | none => simp [collect, h]
    | some s =>
      cases hr : restore s input with
      | none => simp [collect, h, hr]
      | some r => simp [collect, h, hr, faithful input s r h hr]

/-- Rechecking an edited entry against an independent module projection.
    The snapshot may itself be the result of a previous edit. Separability
    includes pending constraints, observations and the order of diagnostics. -/
theorem edit {Programs : Type} (check : Input → Result)
    (library : Input → Programs) (project : Result → Programs)
    (resume : Programs → Input → Result) (accept : Input → Input → Bool)
    (isolated : ∀ a b, accept a b → project (check a) = library b)
    (splitCheck : ∀ b, resume (library b) b = check b)
    (finish : Result → Tail → Option Answer) (cache : Option (Entry Input Result))
    (valid : Valid check cache) (input : Input) (tail : Tail) :
    let output := match cache with
      | some old => if accept old.input input then resume (project old.output) input
                    else check input
      | none => check input
    let answer := finish output tail
    let next := match answer with
      | some _ => some (Entry.mk input output)
      | none => cache
    answer = finish (check input) tail ∧ Valid check next ∧ (answer = none → next = cache) := by
  have same : (match cache with
      | some old => if accept old.input input then resume (project old.output) input
                    else check input
      | none => check input) = check input := by
    cases cache with
    | none => rfl
    | some old =>
      simp only
      split
      · rw [valid old rfl, isolated old.input input ‹_›, splitCheck]
      · rfl
  dsimp only
  rw [same]
  cases finish (check input) tail with
  | none => exact ⟨rfl, valid, fun _ => rfl⟩
  | some answer =>
    refine ⟨rfl, ?_, by simp⟩
    intro entry h
    cases h
    rfl

namespace Bundled

/-!
Only the context key and the independent recursive components survive.
`Programs` includes their closed solutions, pending dependencies and plans.
`Input` includes the current client's functions, initializers and body.
Unlike `CheckedPrefix.edit`, the cache never needs the old client or the
result of its check. Both declaration checking and finishing can fail.
-/
variable {Key Programs Failure : Type}

structure Pass (Input Key Programs Result Failure Answer : Type) where
  context : Input → Key
  accept : Key → Input → Bool
  check : Input → Except Failure Result
  project : Input → Result → Option Programs
  resume : Programs → Input → Except Failure Result
  finish : Input → Result → Except Failure Answer

variable (p : Pass Input Key Programs Result Failure Answer)

/-- Separate obligations on the implementation. Matching keys must cover
all inputs to the library solve. Projection may decline to save a group.
Resuming checks the current client's declarations in the ordinary order. -/
structure Sound (library : Key → Programs) : Prop where
  context : ∀ k i, p.accept k i → library k = library (p.context i)
  project : ∀ i r s, p.check i = .ok r → p.project i r = some s →
    s = library (p.context i)
  resume : ∀ k i, p.accept k i → p.resume (library (p.context i)) i = p.check i

abbrev Cache (Key Programs : Type) := Option (Entry Key Programs)

def headers (cache : Cache Key Programs) (i : Input) : Except Failure Result :=
  match cache with
  | some old => if p.accept old.input i then p.resume old.output i else p.check i
  | none => p.check i

def inspect (cache : Cache Key Programs) (i : Input) :
    Except Failure Answer × Cache Key Programs :=
  match headers p cache i with
  | .error e => (.error e, cache)
  | .ok r =>
    match p.finish i r with
    | .error e => (.error e, cache)
    | .ok a =>
      match p.project i r with
      | none => (.ok a, cache)
      | some s => (.ok a, some ⟨p.context i, s⟩)

variable {library : Key → Programs}

/-- Library inputs read along the old execution. A field can denote an
ordered set of declarations or a lookup whose answer can be absence.
The next field may depend on earlier answers. -/
def observed {Field Value : Type} (read : Field → Value) :
    Demand.Client Field Value Programs → List Field
  | .done _ => []
  | .read j next => j :: observed read (next (read j))

/-- Matching just the old observations forces the same choices on the
new client. Even previously present fields outside this slice can change. -/
theorem eager_of_observed {Field Value : Type} (before after : Field → Value)
    (program : Demand.Client Field Value Programs)
    (same : ∀ j ∈ observed before program, before j = after j) :
    Demand.eager before program = Demand.eager after program := by
  induction program with
  | done => rfl
  | read j next ih =>
    simp only [observed] at same
    rw [Demand.eager, Demand.eager, ← same j List.mem_cons_self]
    exact ih (before j) fun k hk => same k (List.mem_cons_of_mem _ hk)

/-- The library solve must factor through its reader. An accepted key can
then differ anywhere outside the validated projection. Saving a solved
prefix and resuming the current entry remain independent obligations. -/
theorem Sound.of_projection {Field Value : Type} (read : Key → Field → Value)
    (program : Demand.Client Field Value Programs)
    (factor : ∀ k, library k = Demand.eager (read k) program)
    (validated : ∀ k i, p.accept k i → ∀ j ∈ observed (read k) program,
      read k j = read (p.context i) j)
    (project : ∀ i r s, p.check i = .ok r → p.project i r = some s →
      s = library (p.context i))
    (resume : ∀ k i, p.accept k i → p.resume (library (p.context i)) i = p.check i) :
    Sound p library where
  context k i hit := by
    rw [factor k, factor (p.context i)]
    exact eager_of_observed _ _ program (validated k i hit)
  project := project
  resume := resume

theorem step (sound : Sound p library) (cache : Cache Key Programs)
    (valid : Valid library cache) (i : Input) :
    let next := inspect p cache i
    next.1 = (p.check i).bind (p.finish i) ∧ Valid library next.2 ∧
      ∀ e, next.1 = .error e → next.2 = cache := by
  have same : headers p cache i = p.check i := by
    unfold headers
    cases cache with
    | none => rfl
    | some old =>
      simp only
      split
      · rename_i hit
        rw [valid old rfl, sound.context _ _ hit, sound.resume _ _ hit]
      · rfl
  simp only [inspect, same]
  cases h : p.check i with
  | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
  | ok r =>
    simp only [Except.bind]
    cases p.finish i r with
    | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
    | ok a =>
      cases saved : p.project i r with
      | none => exact ⟨rfl, valid, fun _ _ => rfl⟩
      | some s =>
        refine ⟨rfl, ?_, by simp⟩
        intro entry eq
        cases eq
        exact sound.project _ _ _ h saved

/-- Each request is a separate check, including those following an error. -/
def run : List Input → Cache Key Programs → List (Except Failure Answer) × Cache Key Programs
  | [], cache => ([], cache)
  | i :: rest, cache =>
    let next := inspect p cache i
    let later := run rest next.2
    (next.1 :: later.1, later.2)

theorem run_exact (sound : Sound p library) (inputs : List Input)
    (cache : Cache Key Programs) (valid : Valid library cache) :
    (run p inputs cache).1 = inputs.map (fun i => (p.check i).bind (p.finish i)) ∧
    Valid library (run p inputs cache).2 := by
  induction inputs generalizing cache with
  | nil => exact ⟨rfl, valid⟩
  | cons i rest ih =>
    have first := step p sound cache valid i
    have later := ih _ first.2.1
    simp only [run, List.map_cons, first.1, later.1, later.2, and_self]

namespace Bounded

variable (capacity : Nat) (sameFamily : Key → Key → Bool)

def Valid (library : Key → Programs) (cache : List (Entry Key Programs)) : Prop :=
  cache.length ≤ capacity ∧ ∀ e ∈ cache, e.output = library e.input

/-- Family identity only controls eviction. The full acceptance predicate
    determines which entry, if any, can supply the current declarations. -/
def promote (cache : List (Entry Key Programs)) (entry : Entry Key Programs) :=
  (entry :: cache.filter (fun old => !sameFamily old.input entry.input)).take capacity

theorem promote_valid (cache : List (Entry Key Programs)) (valid : Valid capacity library cache)
    (entry : Entry Key Programs) (ok : entry.output = library entry.input) :
    Valid capacity library (promote capacity sameFamily cache entry) := by
  refine ⟨List.length_take_le _ _, ?_⟩
  intro e he
  rcases List.mem_cons.mp (List.mem_of_mem_take he) with rfl | kept
  · exact ok
  · exact valid.2 e (List.mem_filter.mp kept).1

/-- A hit keeps its original key and plans. A miss may produce a new
    projection. Neither is published until the current client succeeds. -/
def inspect (cache : List (Entry Key Programs)) (i : Input) :
    Except Failure Answer × List (Entry Key Programs) :=
  let hit := cache.find? (fun e => p.accept e.input i)
  let result := match hit with
    | some old => p.resume old.output i
    | none => p.check i
  match result with
  | .error e => (.error e, cache)
  | .ok r =>
    match p.finish i r with
    | .error e => (.error e, cache)
    | .ok a =>
      let saved := hit.orElse fun _ => (p.project i r).map (Entry.mk (p.context i))
      (.ok a, saved.elim cache (promote capacity sameFamily cache))

theorem step (sound : Sound p library) (cache : List (Entry Key Programs))
    (valid : Valid capacity library cache) (i : Input) :
    let next := inspect p capacity sameFamily cache i
    next.1 = (p.check i).bind (p.finish i) ∧ Valid capacity library next.2 ∧
      ∀ e, next.1 = .error e → next.2 = cache := by
  simp only [inspect]
  cases found : cache.find? (fun e => p.accept e.input i) with
  | some old =>
    have accepted := List.find?_some found
    have ok := valid.2 old (List.mem_of_find?_eq_some found)
    simp only [ok, sound.context _ _ accepted, sound.resume _ _ accepted]
    cases p.check i with
    | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
    | ok r =>
      simp only [Except.bind]
      cases p.finish i r with
      | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
      | ok => exact ⟨rfl, promote_valid capacity sameFamily cache valid old ok, by simp⟩
  | none =>
    cases h : p.check i with
    | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
    | ok r =>
      simp only [Except.bind]
      cases p.finish i r with
      | error => exact ⟨rfl, valid, fun _ _ => rfl⟩
      | ok =>
        dsimp only
        cases saved : p.project i r with
        | none => exact ⟨rfl, valid, fun _ _ => rfl⟩
        | some s =>
          exact ⟨rfl, promote_valid capacity sameFamily cache valid ⟨p.context i, s⟩
            (sound.project _ _ _ h saved), by simp⟩

def run : List Input → List (Entry Key Programs) →
    List (Except Failure Answer) × List (Entry Key Programs)
  | [], cache => ([], cache)
  | i :: rest, cache =>
    let next := inspect p capacity sameFamily cache i
    let later := run rest next.2
    (next.1 :: later.1, later.2)

theorem run_exact (sound : Sound p library) (inputs : List Input)
    (cache : List (Entry Key Programs)) (valid : Valid capacity library cache) :
    (run p capacity sameFamily inputs cache).1 =
      inputs.map (fun i => (p.check i).bind (p.finish i)) ∧
    Valid capacity library (run p capacity sameFamily inputs cache).2 := by
  induction inputs generalizing cache with
  | nil => exact ⟨rfl, valid⟩
  | cons i rest ih =>
    have first := step p capacity sameFamily sound cache valid i
    have later := ih _ first.2.1
    simp only [run, List.map_cons, first.1, later.1, later.2, and_self]

end Bounded

/-!
The first client has no in-memory entry. A build can supply an image
of a checked projection. The current key must match before decoding,
and decoding can still fail when rebinding sites or dependencies.
-/
variable {Image : Type}

structure Embedded (Input Key Image Programs : Type) where
  lookup : Input → Option (Entry Key Image)
  decode : Image → Input → Option Programs

variable (images : Embedded Input Key Image Programs)

/-- A successful decode under an accepted key must reproduce a projection
from a successful build. The build input can differ from the client.
This premise concerns the producer and the decoder, including relocation. -/
def Trusted : Prop :=
  ∀ i entry s, images.lookup i = some entry → p.accept entry.input i →
    images.decode entry.output i = some s →
    ∃ b r a, entry.input = p.context b ∧ p.check b = .ok r ∧
      p.finish b r = .ok a ∧ p.project b r = some s

/-- Consult the embedded image only on the ordinary check path. The
in-memory cache is still updated by `inspect` after the client succeeds. -/
def withEmbedded : Pass Input Key Programs Result Failure Answer :=
  { p with check := fun i =>
      match images.lookup i with
      | none => p.check i
      | some entry =>
        if p.accept entry.input i then
          match images.decode entry.output i with
          | none => p.check i
          | some s => p.resume s i
        else p.check i }

theorem embedded_exact (sound : Sound p library) (trusted : Trusted p images) (i : Input) :
    (withEmbedded p images).check i = p.check i := by
  simp only [withEmbedded]
  cases found : images.lookup i with
  | none => rfl
  | some entry =>
    simp only
    split
    · rename_i accepted
      cases decoded : images.decode entry.output i with
      | none => rfl
      | some s =>
        obtain ⟨b, r, _, key, checked, _, projected⟩ := trusted i entry s found accepted decoded
        rw [sound.project b r s checked projected, ← key, sound.context _ _ accepted]
        exact sound.resume _ _ accepted
    · rfl

/-- From an empty cache, every answer or diagnostic and the final cache
agree with the same sequence of checks without any embedded images. -/
theorem cold_run_exact (sound : Sound p library) (trusted : Trusted p images)
    (inputs : List Input) :
    run (withEmbedded p images) inputs none = run p inputs none := by
  have same : withEmbedded p images = p := by
    change { p with check := (withEmbedded p images).check } = p
    rw [funext (embedded_exact p images sound trusted)]
  rw [same]

namespace Delayed

/-!
Within one request, a cut is identified by the initializer position and
the ordered declaration slots of the group ready *in the current state*.
Only the delayed inference job can use a record. Ordinary jobs include
the actual initializers and all checks of client code. State includes
observable output as well as the solver state. Failure can include the
output prefix and the first diagnostic with its location.
-/
structure Cut where
  index : Nat
  group : List Nat
  deriving DecidableEq

inductive Job (State Failure : Type) where
  | ordinary (execute : State → Except Failure State)
  | delayed (ready : State → Cut)

variable {State : Type}
variable (solve : Cut → State → Except Failure State)
variable (restore : Image → State → Option State)

def check : List (Job State Failure) → State → Except Failure State
  | [], s => .ok s
  | .ordinary execute :: rest, s => (execute s).bind (check rest)
  | .delayed ready :: rest, s => (solve (ready s) s).bind (check rest)

/-- A miss before installation discards the entire remaining recording.
    Resume ordinary inference from the current cut, without repeating the
    initializer or any successful step. -/
def replay : List (Job State Failure) → List (Entry Cut Image) → State → Except Failure State
  | [], _, s => .ok s
  | .ordinary execute :: rest, saved, s => (execute s).bind (replay rest saved)
  | .delayed ready :: rest, [], s => check solve (.delayed ready :: rest) s
  | .delayed ready :: rest, entry :: more, s =>
    if entry.input = ready s then
      match restore entry.output s with
      | some next => replay rest more next
      | none => check solve (.delayed ready :: rest) s
    else check solve (.delayed ready :: rest) s

/-- The state guard and decoder must either miss without changing state
    or install precisely the result of a successful solve at that cut.
    This is a local obligation on the records, not on the whole run. -/
def TrustedSteps (saved : List (Entry Cut Image)) : Prop :=
  ∀ entry ∈ saved, ∀ s next, restore entry.output s = some next →
    solve entry.input s = .ok next

theorem replay_exact (jobs : List (Job State Failure)) (saved : List (Entry Cut Image))
    (trusted : TrustedSteps solve restore saved) (s : State) :
    replay solve restore jobs saved s = check solve jobs s := by
  induction jobs generalizing saved s with
  | nil => rfl
  | cons job rest ih =>
    cases job with
    | ordinary execute =>
      rw [replay, check]
      cases execute s with
      | error e => rfl
      | ok next => exact ih saved trusted next
    | delayed ready =>
      cases saved with
      | nil => rfl
      | cons entry more =>
        rw [replay]
        split
        · rename_i same
          cases hit : restore entry.output s with
          | none => rfl
          | some next =>
            have step := trusted entry (.head _) s next hit
            rw [same] at step
            rw [check, step]
            exact ih more (fun e he => trusted e (.tail _ he)) next
        · rfl

end Delayed

end Bundled

end CheckedPrefix

/-!
The disk entry is one closed, checked input. Input includes the compiler
and the ordered resolution of *all* sources. A miss can select a different
machine or a diagnostic. In particular a run with a post-execution check
does not supply an image. The host is an argument to dispatch, never part
of the record. No assumption is made about success of the execution.
-/
namespace CheckedImage

variable {Input Image Other Host Answer : Type} [DecidableEq Input]

structure Record (Input Image : Type) where
  input : Input
  image : Image

def Valid (check : Input → Except Other Image) (record : Option (Record Input Image)) : Prop :=
  ∀ r, record = some r → check r.input = .ok r.image

def publish (check : Input → Except Other Image) (previous : Option (Record Input Image))
    (examined saved : Input) : Option (Record Input Image) :=
  if examined = saved then
    match check examined with
    | .ok image => some ⟨examined, image⟩
    | .error _ => previous
  else previous

theorem publish_valid (check : Input → Except Other Image)
    (previous : Option (Record Input Image)) (valid : Valid check previous)
    (examined saved : Input) :
    Valid check (publish check previous examined saved) ∧
      (examined ≠ saved → publish check previous examined saved = previous) := by
  by_cases h : examined = saved
  · simp only [publish, ite_eq_left h]
    constructor
    · cases e : check examined with
      | error => exact valid
      | ok image =>
        intro r hr
        cases hr
        exact e
    · exact fun ne => (ne h).elim
  · simp [publish, h, valid]

def choose (check : Input → Except Other Image) (record : Option (Record Input Image))
    (current : Input) : Except Other Image :=
  match record with
  | some r => if r.input = current then .ok r.image else check current
  | none => check current

-- Even if a different valid generation has replaced the one originally
-- written, a reader needs only the single generation it obtained.
theorem dispatch_exact (check : Input → Except Other Image)
    (record : Option (Record Input Image)) (valid : Valid check record)
    (dispatch : Except Other Image → Host → Answer) (current : Input) (host : Host) :
    dispatch (choose check record current) host = dispatch (check current) host := by
  cases record with
  | none => rfl
  | some r =>
    by_cases h : r.input = current
    · subst current
      simp [choose, valid r rfl]
    · simp [choose, h]

end CheckedImage

namespace Examples

def chainDependencies : Dependencies
  | 0 => []
  | n + 1 => [Fin.last n]

/-- Changing the first module while preserving its interface recompiles that
module alone; the two dependent modules reuse their old artifacts. -/
theorem unchanged_interface_stops_recompilation :
    let compile := fun (source : Nat) (dependencies : List Nat) => (source + dependencies.sum) % 2
    let before := fun (_ : Nat) => 0
    let after := fun (node : Nat) => if node = 0 then 2 else 0
    (rebuild compile before after chainDependencies chainDependencies 3
      (build compile before chainDependencies 3)).2 = [0] := by
  decide

end Examples

end Yulang.ModuleInterfaceCache

namespace Yulang.ModuleInterfaceCache.Publication

/- The deployment key includes the compiler, resolution trace and source
   revisions. A caller can change its final expression. Its checks and
   initialization are still carried out by the continuation. -/
variable {Key Interface Image Result : Type} [DecidableEq Key]

def useLocal (check : Key → List Interface) (read : Image → Option Interface)
    (current : Key) (record : Option (Key × List Image)) : List Interface :=
  match record with
  | none => check current
  | some (saved, images) =>
    if saved = current then
      match images.mapM read with
      | none => check current
      | some xs => xs
    else check current

/-- The premise covers complete ordered observations on a local hit.
    A foreign claim that a release was checked does not establish it.
    No prefix is used if even a single declaration cannot be restored. -/
theorem local_exact (check : Key → List Interface) (read : Image → Option Interface)
    (current : Key) (record : Option (Key × List Image))
    (verified : ∀ k images exports, record = some (k, images) →
      images.mapM read = some exports → exports = check k)
    (client : List Interface → Result) :
    client (useLocal check read current record) = client (check current) := by
  cases h : record with
  | none => rfl
  | some pair =>
    obtain ⟨k, images⟩ := pair
    simp only [useLocal]
    split
    · next eq =>
      cases r : images.mapM read with
      | none => rfl
      | some xs => simp [verified k images xs h r, eq]
    · rfl

/-- Produce a record locally only if every export can be saved. -/
def publish (check : Key → List Interface) (write : Interface → Option Image) (k : Key) :
    Option (Key × List Image) :=
  ((check k).mapM write).map (k, ·)

private theorem decode (write : Interface → Option Image) (read : Image → Option Interface)
    (exact : ∀ x y, write x = some y → read y = some x)
    (xs : List Interface) (ys : List Image) (saved : xs.mapM write = some ys) :
    ys.mapM read = some xs := by
  induction xs generalizing ys with
  | nil => simp at saved; subst ys; rfl
  | cons x xs ih =>
    cases h : write x with
    | none => simp [List.mapM_cons, h] at saved
    | some y =>
      cases t : xs.mapM write with
      | none => simp [List.mapM_cons, h, t] at saved
      | some zs =>
        simp [List.mapM_cons, h, t] at saved
        subst ys
        simp [List.mapM_cons, exact x y h, ih zs t]

/-- Changing clients or release keys is safe under the one-declaration
    round trip, including when only a prefix could be encoded. -/
theorem published_exact (check : Key → List Interface) (write : Interface → Option Image)
    (read : Image → Option Interface)
    (exact : ∀ x y, write x = some y → read y = some x)
    (saved current : Key) (client : List Interface → Result) :
    client (useLocal check read current (publish check write saved)) =
      client (check current) := by
  apply local_exact
  intro k images exports stored restored
  unfold publish at stored
  cases h : (check saved).mapM write with
  | none => simp [h] at stored
  | some ys =>
    simp [h] at stored
    obtain ⟨rfl, rfl⟩ := stored
    rw [decode write read exact _ _ h] at restored
    exact (Option.some.inj restored).symm

end Yulang.ModuleInterfaceCache.Publication

namespace Yulang.ModuleInterfaceCache.Scheduled

/- A key includes the original declaration and its lexical environment.
   Independent singletons have a context-independent interface. Other
   components may read and change the entire state. -/
variable {Key Interface Image State Failure : Type}

inductive Component (Key Interface State Failure : Type) where
  | ordinary (check : State → Except Failure State)
  | independent (key : Key) (install : Interface → State → Except Failure State)

def run (infer : Key → Interface) (cached : Key → Option Interface) :
    List (Component Key Interface State Failure) → State → Except Failure State
  | [], s => .ok s
  | job :: jobs, s =>
    let step := match job with
      | .ordinary check => check s
      | .independent k install =>
        match cached k with
        | none => install (infer k) s
        | some x => install x s
    match step with
    | .error e => .error e
    | .ok next => run infer cached jobs next

/-- Previously verified singletons can be restored at their scheduled
    positions. Other jobs can include client checks, initializers and recursive
    declarations. The first error is part of the result. -/
theorem sparse_exact (infer : Key → Interface) (write : Interface → Option Image)
    (read : Image → Option Interface) (saved : Key → Option Image)
    (verified : ∀ k i, saved k = some i → write (infer k) = some i)
    (roundtrip : ∀ x i, write x = some i → read i = some x)
    (jobs : List (Component Key Interface State Failure)) (s : State) :
    run infer (fun k => (saved k).bind read) jobs s =
      run infer (fun _ => none) jobs s := by
  induction jobs generalizing s with
  | nil => rfl
  | cons job jobs ih =>
    cases job with
    | ordinary check =>
      cases h : check s <;> simp [run, h, ih]
    | independent k install =>
      have same : (saved k).bind read = none ∨ (saved k).bind read = some (infer k) := by
        cases h : saved k with
        | none => exact Or.inl rfl
        | some i => exact Or.inr (roundtrip _ _ (verified _ _ h))
      rcases same with h | h <;>
        cases t : install (infer k) s <;> simp [run, h, t, ih]

open Yulang.ModuleIncremental

/-!
The pure projection of an eligible singleton now depends on its complete
ordered list of earlier interfaces. A slot key identifies the declaration
and all other immutable inputs. Changed clients can add arbitrary ordinary
jobs. Components that cannot be projected this way remain ordinary.
-/
variable {n : Nat}

private def unavailable (eligible : Fin n → Bool) (slots : Fin n → Option Image)
    (i : Nat) : Bool :=
  if h : i < n then !eligible ⟨i, h⟩ || (slots ⟨i, h⟩).isNone else true

/-- On either pass, skip precisely the missing or ineligible slots and
    their transitive callers. Earlier slots are indexed by `Fin i`. -/
def closed (deps : Dependencies) (eligible : Fin n → Bool) (slots : Fin n → Option Image) :
    Fin n → Option Image :=
  let skip := dirty (unavailable eligible slots) deps n
  fun i => if skip i then none else slots i

private theorem closed_miss (deps : Dependencies) (eligible : Fin n → Bool)
    (slots : Fin n → Option Image) (i : Fin n) :
    closed deps eligible slots i = none ↔ Affected (unavailable eligible slots) deps i := by
  by_cases h : dirty (unavailable eligible slots) deps n i = true
  · simp [closed, h, (dirty_exact _ _ _ _).mp h]
  · have clean := mt (dirty_exact _ _ _ _).mpr h
    have present : slots i ≠ none := by
      intro missing
      exact clean (.changed _ (by simp [unavailable, i.isLt, missing]))
    simp [closed, h, clean, present]

/-- The transitive guard can be checked one component at a time by
    consulting just the outcomes of its direct predecessors. -/
theorem closed_none_iff (deps : Dependencies) (eligible : Fin n → Bool)
    (slots : Fin n → Option Image) (i : Fin n) :
    closed deps eligible slots i = none ↔
      eligible i = false ∨ slots i = none ∨
      ∃ j ∈ deps i, closed deps eligible slots ⟨j, Nat.lt_trans j.isLt i.isLt⟩ = none := by
  rw [closed_miss, affected_iff]
  simp only [closed_miss]
  simp [unavailable, i.isLt, or_assoc]

/-- Producer guard. A failing encoder or a failed eligibility check at
    any depth also suppresses publication of the dependent record. -/
def publish (infer : Key → List Interface → Interface) (write : Interface → Option Image)
    (source : Nat → Key) (deps : Dependencies) (eligible : Fin n → Bool) :
    Fin n → Option Image :=
  let checked := build infer source deps n
  closed deps eligible (fun i => write (checked i))

variable [DecidableEq Key]

/-- Reader guard. Compare identities and ordered edges in the two clients.
    Rejecting a predecessor prevents reuse even if this slot matches. -/
def admit (before after : Nat → Key) (oldDeps newDeps : Dependencies)
    (eligible : Fin n → Bool) (saved : Fin n → Option Image) : Fin n → Option Image :=
  closed newDeps (fun i => eligible i && decide (before i = after i ∧ oldDeps i = newDeps i)) saved

/-- Only a round trip of one interface is assumed. Agreement of the
    transitive inputs is derived from the guards, not required of clients.
    Installations, initializers and diagnostics still follow the current
    client's schedule, including on the first failure. -/
theorem dependent_exact (infer : Key → List Interface → Interface)
    (write : Interface → Option Image) (read : Image → Option Interface)
    (roundtrip : ∀ x i, write x = some i → read i = some x)
    (before after : Nat → Key) (oldDeps newDeps : Dependencies)
    (capture restore : Fin n → Bool)
    (jobs : List (Component (Fin n) Interface State Failure)) (s : State) :
    let saved := publish infer write before oldDeps capture
    let hits := admit before after oldDeps newDeps restore saved
    run (build infer after newDeps n) (fun i => (hits i).bind read) jobs s =
      run (build infer after newDeps n) (fun _ => none) jobs s := by
  intro saved hits
  apply sparse_exact _ write _ hits _ roundtrip
  intro i image hit
  let eligible := fun j : Fin n =>
    restore j && decide (before j = after j ∧ oldDeps j = newDeps j)
  have keys : ∀ j, unavailable eligible saved j = false →
      before j = after j ∧ oldDeps j = newDeps j := by
    intro j clean
    unfold unavailable at clean
    split at clean
    · simp [eligible] at clean
      exact clean.1.2
    · contradiction
  change closed newDeps eligible saved i = some image at hit
  simp only [closed] at hit
  split at hit
  · contradiction
  · rename_i clean
    rw [← clean_build_changed_graph infer before after oldDeps newDeps
      (unavailable eligible saved) keys n i (by simpa using clean)]
    simp only [saved, publish, closed] at hit
    split at hit
    · contradiction
    · exact hit

end Yulang.ModuleInterfaceCache.Scheduled
