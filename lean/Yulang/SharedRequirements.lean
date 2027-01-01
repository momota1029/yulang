import Std

/-!
# Sharing record requirements along a discovery forest

A vertex is registered even for an empty record demand. Edges point
towards suppliers. A fixed field of a spread blocks just that key.
During discovery a registered value is immutable. After discovery
new keys propagate individually on all unblocked edges.
-/
namespace Yulang.SharedRequirements

abbrev Table (V K : Type) := V → Option (List K)
abbrev Edges (V : Type) := List (V × V)
abbrev Facts (V K : Type) := V → K → Prop

variable {V K : Type} (edge : V → V → Prop) (pass : V → K → Prop)

def has (t : Table V K) (i : V) (k : K) := k ∈ (t i).getD []

inductive Closure (seed : Facts V K) : Facts V K
  | start {i k} : seed i k → Closure seed i k
  | step {i j k} : Closure seed i k → edge i j → pass i k → Closure seed j k

def Paid (t : Facts V K) (i j : V) := ∀ k, t i k → pass i k → t j k

variable [DecidableEq V]

def install (t : Table V K) (j : V) (keys : List K) : Table V K :=
  fun v => if v = j then some keys else t v

/-- Discovery and examination of an edge are separate events. A copy
installs all the source keys. A barrier installs the empty list. -/
inductive Forest (seed : Table V K) : Table V K → Edges V → Edges V → Prop
  | start : Forest seed seed [] []
  | discover {t paid later i j ks} : Forest seed t paid later → edge i j →
      t i ≠ none → t j = none → (∀ k ∈ ks, has t i k ∧ pass i k) →
      Forest seed (install t j ks) paid later
  | share {t paid later i j} : Forest seed t paid later → t i ≠ none →
      Paid pass (has t) i j → Forest seed t ((i,j)::paid) later
  | defer {t paid later i j} : Forest seed t paid later →
      Forest seed t paid ((i,j)::later)

variable {edge pass} {seed t : Table V K} {paid later : Edges V} {i j : V}

theorem Forest.copy (h : Forest edge pass seed t paid later) (e : edge i j)
    {ks} (src : t i = some ks) (dst : t j = none) (clear : ∀ k ∈ ks, pass i k) :
    Forest edge pass seed (install t j ks) ((i,j)::paid) later := by
  have ne : i ≠ j := fun eq => by simp [eq, dst] at src
  refine .share (.discover h e (by simp [src]) dst ?_) ?_ ?_
  · exact fun k hk => ⟨by simpa [has, src] using hk, clear k hk⟩
  · simp [install, ne, src]
  · simp only [Paid, has, install, ne, ↓reduceIte, src]
    exact fun _ hk _ => hk

theorem Forest.barrier (h : Forest edge pass seed t paid later) (e : edge i j)
    (src : t i ≠ none) (dst : t j = none) :
    Forest edge pass seed (install t j []) paid ((i,j)::later) :=
  .defer (.discover h e src dst (by simp))

omit [DecidableEq V] in
private theorem present {k : K} (hk : has t i k) : t i ≠ none := by
  intro absent
  simp [has, absent] at hk

private theorem unchanged {ks : List K} (dst : t j = none) (src : t i ≠ none) :
    install t j ks i = t i := by
  have ne : i ≠ j := fun eq => src (eq.symm ▸ dst)
  simp [install, ne]

private theorem keep {ks : List K} (dst : t j = none) {k : K} (hk : has t i k) :
    has (install t j ks) i k := by
  simpa only [has, unchanged dst (present hk)] using hk

theorem Forest.valid (h : Forest edge pass seed t paid later) :
    (∀ i k, has seed i k → has t i k) ∧
    (∀ i k, has t i k → Closure edge pass (has seed) i k) ∧
    ∀ i j, (i,j) ∈ paid → t i ≠ none ∧ Paid pass (has t) i j := by
  induction h with
  | start => exact ⟨fun _ _ h => h, fun _ _ h => .start h, by simp⟩
  | @discover t ps ds x y ks _ e _ dst new ih =>
    refine ⟨fun i k hk => keep dst (ih.1 i k hk), ?_, ?_⟩
    · intro v k hk
      by_cases eq : v = y
      · subst v
        have hit := new k (by simpa [has, install] using hk)
        exact .step (ih.2.1 x k hit.1) e hit.2
      exact ih.2.1 v k (by simpa [has, install, eq] using hk)
    · intro i j mem
      obtain ⟨src, done⟩ := ih.2.2 i j mem
      refine ⟨by rwa [unchanged dst src], fun k hk clear => keep dst (done k ?_ clear)⟩
      simpa only [has, unchanged dst src] using hk
  | share _ src done ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    intro i j mem
    rcases List.mem_cons.mp mem with eq | prev
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨src, done⟩
    exact ih.2.2 i j prev
  | defer _ ih => exact ih

def Complete (edge : V → V → Prop) (t : Table V K) (paid later : Edges V) :=
  ∀ i j, t i ≠ none → edge i j → (i,j) ∈ paid ∨ (i,j) ∈ later

/-- Presence is independent of all field masks. In particular the empty
record demand reaches a supplier even through a fully shadowed spread. -/
theorem Forest.registered (h : Forest edge pass seed t paid later)
    (visited : ∀ i j, t i ≠ none → edge i j → t j ≠ none) (x : V) :
    t x ≠ none ↔ Closure edge (fun _ (_ : Unit) => True) (fun i _ => seed i ≠ none) x () := by
  have seen : (∀ v, seed v ≠ none → t v ≠ none) ∧
      ∀ v, t v ≠ none →
        Closure edge (fun _ (_ : Unit) => True) (fun i _ => seed i ≠ none) v () := by
    clear visited
    induction h with
    | start => exact ⟨fun _ p => p, fun _ p => .start p⟩
    | @discover t _ _ i j _ _ e src dst _ ih =>
      constructor
      · intro v hv
        rw [unchanged dst (ih.1 v hv)]
        exact ih.1 v hv
      · intro v hv
        by_cases eq : v = j
        · subst v
          exact .step (ih.2 i src) e trivial
        exact ih.2 v (by simpa [install, eq] using hv)
    | share _ _ _ ih | defer _ ih => exact ih
  refine ⟨seen.2 x, ?_⟩
  intro need
  generalize unit : () = u at need
  induction need with
  | start p => exact seen.1 _ p
  | step _ e _ ih => exact visited _ _ (ih unit) e

/-- The only new sources required from the frozen forest are missing
keys on deferred edges. -/
def Delta (edge : V → V → Prop) (pass : V → K → Prop) (t : Table V K)
    (later : Edges V) (j : V) (k : K) :=
  ∃ i, (i,j) ∈ later ∧ edge i j ∧ has t i k ∧ pass i k ∧ ¬has t j k

theorem Forest.exact (h : Forest edge pass seed t paid later)
    (done : Complete edge t paid later) (x : V) (k : K) :
    Closure edge pass (has seed) x k ↔
      has t x k ∨ Closure edge pass (Delta edge pass t later) x k := by
  obtain ⟨kept, sound, sent⟩ := h.valid
  constructor
  · intro need
    induction need with
    | start hk => exact .inl (kept _ _ hk)
    | @step i j k _ e clear ih =>
      rcases ih with old | growing
      · by_cases hit : has t j k
        · exact .inl hit
        have wait := (done i j (present old) e).resolve_left
          (fun p => hit ((sent i j p).2 k old clear))
        exact .inr (.start ⟨i, wait, e, old, clear, hit⟩)
      exact .inr (.step growing e clear)
  · rintro (old | growing)
    · exact sound _ _ old
    induction growing with
    | start d =>
      obtain ⟨i, _, e, old, clear, _⟩ := d
      exact .step (sound _ _ old) e clear
    | step _ e clear ih => exact .step ih e clear

section Replay
omit [DecidableEq V]

/-- Every new key schedules a full unblocked scan. A deferred edge can
read the current keys, including later additions. Retiring an edge or a
scan requires the corresponding transfers to have been completed. -/
inductive Run (edge : V → V → Prop) (pass : V → K → Prop) :
    Facts V K → Edges V → List (V × K) → Facts V K → Prop
  | done {s} : Run edge pass s [] [] s
  | transfer {s ds q r i j k} : edge i j → s i k → pass i k → ¬s j k →
      Run edge pass (fun x a => s x a ∨ x = j ∧ a = k) ds ((j,k)::q) r →
      Run edge pass s ds q r
  | finishEdge {s ds q r i j} : Paid pass s i j →
      Run edge pass s ds q r → Run edge pass s ((i,j)::ds) q r
  | finishKey {s ds q r i k} : (∀ j, edge i j → pass i k → s j k) →
      Run edge pass s ds q r → Run edge pass s ds ((i,k)::q) r

private theorem finish {s r : Facts V K} {jobs : List (V × K)}
    (run : Run edge pass s later jobs r)
    (kept : ∀ x k, has seed x k → s x k)
    (sound : ∀ x k, s x k → Closure edge pass (has seed) x k)
    (owed : ∀ i j k, edge i j → s i k → pass i k →
      s j k ∨ (i,j) ∈ later ∨ (i,k) ∈ jobs) :
    ∀ x k, r x k ↔ Closure edge pass (has seed) x k := by
  induction run with
  | done =>
    intro x k
    refine ⟨sound x k, ?_⟩
    intro h
    induction h with
    | start hk => exact kept _ _ hk
    | step _ e clear ih => simpa using owed _ _ _ e ih clear
  | transfer e known clear _ _ ih =>
    refine ih (fun x k h => .inl (kept x k h)) ?_ ?_
    · rintro x k (old | ⟨rfl,rfl⟩)
      · exact sound x k old
      exact .step (sound _ _ known) e clear
    · rintro i j k step (old | ⟨rfl,rfl⟩) ok
      · rcases owed i j k step old ok with hit | pending | pending
        · exact .inl (.inl hit)
        · exact .inr (.inl pending)
        · exact .inr (.inr (.tail _ pending))
      exact .inr (.inr List.mem_cons_self)
  | finishEdge ready _ ih =>
    refine ih kept sound ?_
    intro i j k step key clear
    rcases owed i j k step key clear with hit | pending | pending
    · exact .inl hit
    · rcases List.mem_cons.mp pending with eq | rest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .inl (ready _ key clear)
      exact .inr (.inl rest)
    exact .inr (.inr pending)
  | finishKey ready _ ih =>
    refine ih kept sound ?_
    intro i j k step key clear
    rcases owed i j k step key clear with hit | pending | pending
    · exact .inl hit
    · exact .inr (.inl pending)
    rcases List.mem_cons.mp pending with eq | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inl (ready _ step clear)
    exact .inr (.inr rest)

end Replay

theorem Run.exact {r : Facts V K} (h : Forest edge pass seed t paid later)
    (done : Complete edge t paid later) (run : Run edge pass (has t) later [] r) :
    ∀ x k, r x k ↔ Closure edge pass (has seed) x k := by
  obtain ⟨kept, sound, sent⟩ := h.valid
  refine finish run kept sound ?_
  intro i j k e old clear
  rcases done i j (present old) e with p | wait
  · exact .inl ((sent i j p).2 k old clear)
  exact .inr (.inl wait)

def line (n i j : Nat) := i < n ∧ j = i + 1

def prefixTable (ks : List K) (n : Nat) : Table Nat K :=
  fun i => if i ≤ n then some ks else none

def scanned (n : Nat) : Edges Nat :=
  ((List.range n).map fun i => (i, i + 1)).reverse

/-- One seed, n edges, no shadows. Count whole-set edge transfers and
the sum of their widths. For distinct keys the latter counts the edge
visits made by a separate traversal per key. -/
theorem chain_cost (ks : List K) (n : Nat) :
    Forest (line n) (fun _ _ => True) (prefixTable ks 0)
      (prefixTable ks n) (scanned n) [] ∧
    Complete (line n) (prefixTable ks n) (scanned n) [] ∧
    (scanned n).length = n ∧
      ((scanned n).map fun e => ((prefixTable ks n e.1).getD []).length).sum =
        n * ks.length := by
  have build (m : Nat) (le : m ≤ n) :
      Forest (line n) (fun _ _ => True) (prefixTable ks 0)
        (prefixTable ks m) (scanned m) [] := by
    induction m with
    | zero => exact .start
    | succ m ih =>
      have update : install (prefixTable ks m) (m+1) ks = prefixTable ks (m+1) := by
        funext i
        simp only [install, prefixTable]
        repeat' split
        all_goals first | rfl | omega
      have advance := (ih (by omega)).copy (i := m) (j := m+1) (ks := ks)
        ⟨le, rfl⟩ (by simp [prefixTable]) (by simp [prefixTable]) (by simp)
      rw [update] at advance
      simpa [scanned, List.range_succ] using advance
  refine ⟨build n (Nat.le_refl _), ?_, by simp [scanned], ?_⟩
  · rintro i j _ ⟨lt, rfl⟩
    exact .inl (by simp [scanned, lt])
  · have same : ((scanned n).map fun e => ((prefixTable ks n e.1).getD []).length) =
        (scanned n).map fun _ => ks.length := by
      apply List.map_congr_left
      intro e h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      simp [prefixTable, Nat.le_of_lt (List.mem_range.mp hi)]
    have total (es : Edges Nat) : (es.map fun _ => ks.length).sum = es.length * ks.length := by
      induction es with
      | nil => simp
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
          Nat.add_comm]
    rw [same, total]
    simp [scanned]

end Yulang.SharedRequirements
