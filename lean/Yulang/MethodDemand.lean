import Yulang.RunPartition

/-!
# Revealing selected method dependencies

The receiver owner, spelling, scope and visibility belong to the resolved
occurrence. The table stores the headers of *all* declarations. An empty
body slot requests a check of that declaration without trying a different
owner. The results do not resolve receivers or establish priority among
fields, effects, dictionaries and ordinary methods.

Edges point from readers to providers. The fixed part includes lexical
dependencies and any other already resolved obligations. The remaining
edges describe actual selections in a fixed complete view. Sound discovery
and coverage of reached readers are premises about a front end.
-/

namespace Yulang.UnifiedInference.MethodDemand
open RunPartition

variable {α ρ ν β γ : Type}

/-- Within one scope each owner/name slot has at most one declaration.
    This assumes duplicate keys were rejected at registration. -/
abbrev Table (ρ ν α : Type) := ρ → ν → Option α

structure Site (ρ ν α : Type) where
  receiver : ρ
  name : ν
  visible : α → Bool

def select (table : Table ρ ν α) (s : Site ρ ν α) : Option α :=
  (table s.receiver s.name).filter s.visible

/-- Outer none means no visible header. Inner none means the method has
    been selected, but its body has yet to supply an interface. -/
def lookup (table : Table ρ ν α) (s : Site ρ ν α) (checked : α → Option β) :
    Option (α × Option β) :=
  (select table s).map fun f => (f, checked f)

variable {table : Table ρ ν α} {s : Site ρ ν α} {f g : α}

theorem lookup_iff (checked : α → Option β) (result : Option β) :
    lookup table s checked = some (f, result) ↔
      table s.receiver s.name = some f ∧ s.visible f = true ∧ checked f = result := by
  simp [lookup, select, Option.filter_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨header, visible⟩, rfl, value⟩
    exact ⟨header, visible, value⟩
  · rintro ⟨header, visible, value⟩
    exact ⟨f, ⟨header, visible⟩, rfl, value⟩

theorem selection_fixed (table : Table ρ ν α) (s : Site ρ ν α) (checked : α → Option β) :
    (lookup table s checked).map Prod.fst = select table s := by
  unfold lookup
  cases select table s <;> rfl

theorem selected_unique {before : α → Option β} {after : α → Option γ}
    {a : Option β} {b : Option γ} (h : lookup table s before = some (f, a))
    (k : lookup table s after = some (g, b)) : f = g :=
  Option.some.inj (((lookup_iff _ _).mp h).1.symm.trans ((lookup_iff _ _).mp k).1)

/-- A blocked request witnesses a true edge if the occurrence and its
    resolved receiver agree with the complete view. -/
def choices (table : Table ρ ν α) (calls : α → Site ρ ν α → Prop) : Edge α :=
  fun i j => ∃ site, calls i site ∧ select table site = some j

theorem blocked_edge {calls : α → Site ρ ν α → Prop} {i : α}
    {checked : α → Option β} (call : calls i s)
    (blocked : lookup table s checked = some (f, none)) : choices table calls i f :=
  ⟨s, call, (selection_fixed table s checked).symm.trans (by rw [blocked]; rfl)⟩

def graph (base known : Edge α) : Edge α := fun i j => base i j ∨ known i j

variable {base actual known next : Edge α} {roots : View α}

theorem reach_mono (inc : ∀ i j, known i j → next i j) {i : α}
    (h : Now (graph base known) roots i) : Now (graph base next) roots i := by
  induction h with
  | root r => exact .root r
  | step _ e ih => exact .step ih (Or.imp_right (inc _ _) e)

/-- A missing edge only requires expansion when its target is outside
    the current view. Edges inside a cycle may already be covered. -/
def Covered (base actual known : Edge α) (roots : View α) : Prop :=
  ∀ i j, Now (graph base known) roots i → actual i j → Now (graph base known) roots j

theorem stopped_iff (sound : ∀ i j, known i j → actual i j) :
    Covered base actual known roots ↔
      Now (graph base known) roots = Now (graph base actual) roots := by
  constructor
  · intro done
    funext i
    apply propext
    refine ⟨reach_mono sound, ?_⟩
    intro reached
    induction reached with
    | root r => exact .root r
    | step _ e ih =>
      exact e.elim (fun b => .step ih (.inl b)) (done _ _ ih)
  · intro eq i j source edge
    rw [eq] at source ⊢
    exact .step source (.inr edge)

theorem discovered_exact (sound : ∀ i j, known i j → actual i j)
    (complete : ∀ i j, Now (graph base known) roots i → actual i j → known i j) :
    Now (graph base known) roots = Now (graph base actual) roots :=
  (stopped_iff sound).mp fun i j src edge => .step src (.inr (complete i j src edge))

/-- The later checker must use full dependencies. Discovery need not
    have investigated any reader outside the early view. -/
theorem check_iff {valid : View α → α → Prop}
    (stable : Stable (graph base actual) valid)
    (sound : ∀ i j, known i j → actual i j) (done : Covered base actual known roots) :
    Checks valid (All α) ↔ Checks valid (Now (graph base known) roots) ∧
      Checks valid (Reach (graph base actual) (fun i => ¬ Now (graph base known) roots i)) := by
  rw [(stopped_iff sound).mp done]
  exact RunPartition.check_iff stable roots

/-- One restart may batch several true dependencies, but it must include
    a new provider required by a reader in the preceding view. -/
inductive Rounds (base actual : Edge α) (roots : View α) : Edge α → Nat → Prop where
  | start : Rounds base actual roots (fun _ _ => False) 0
  | more {before after : Edge α} {n : Nat} {i j : α}
      (prev : Rounds base actual roots before n)
      (keep : ∀ x y, before x y → after x y)
      (sound : ∀ x y, after x y → before x y ∨ actual x y)
      (reader : Now (graph base before) roots i)
      (fresh : ¬ Now (graph base before) roots j)
      (found : after i j) : Rounds base actual roots after (n + 1)

variable {n : Nat}

/-- A concrete miss for a resolved occurrence extends the discovered
    graph without needing any interface for the selected method. -/
theorem Rounds.discover {calls : α → Site ρ ν α → Prop} {i : α}
    {checked : α → Option β} (run : Rounds base (choices table calls) roots known n)
    (reader : Now (graph base known) roots i) (call : calls i s)
    (blocked : lookup table s checked = some (f, none))
    (fresh : ¬ Now (graph base known) roots f) :
    Rounds base (choices table calls) roots
      (fun x y => known x y ∨ (x = i ∧ y = f)) (n + 1) := by
  refine run.more (fun _ _ => Or.inl) ?_ reader fresh (.inr ⟨rfl, rfl⟩)
  rintro x y (old | ⟨rfl, rfl⟩)
  · exact .inl old
  · exact .inr (blocked_edge call blocked)

theorem Rounds.sound (run : Rounds base actual roots known n) :
    ∀ i j, known i j → actual i j := by
  induction run with
  | start => exact fun _ _ h => h.elim
  | more _ _ added _ _ _ ih =>
    exact fun i j h => (added i j h).elim (ih i j) id

theorem Rounds.exact (run : Rounds base actual roots known n)
    (done : Covered base actual known roots) :
    Now (graph base known) roots = Now (graph base actual) roots :=
  (stopped_iff run.sound).mp done

/-- Only initially unreached, ultimately required declarations can pay
    for restarts. A finite list of these suffices, even with duplicates. -/
theorem Rounds.bound (run : Rounds base actual roots known n)
    (pool : List α)
    (cover : ∀ j, Now (graph base actual) roots j → ¬ Now base roots j → j ∈ pool) :
    n ≤ pool.length := by
  have charged : ∃ xs : List α, xs.length = n ∧ xs.Nodup ∧
      ∀ j ∈ xs, Now (graph base known) roots j ∧ ¬ Now base roots j := by
    induction run with
    | start => exact ⟨[], rfl, .nil, by simp⟩
    | @more before after k i j _ keep _ reader fresh found ih =>
      obtain ⟨xs, len, distinct, mem⟩ := ih
      have absent : j ∉ xs := fun h => fresh (mem j h).1
      refine ⟨j :: xs, by simp [len], List.nodup_cons.mpr ⟨absent, distinct⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨.step (reach_mono keep reader) (.inr found), fun h => fresh ?_⟩
        exact least (e := base) (v := Now (graph base before) roots)
          (fun _ _ a b => .step a (.inl b)) (fun _ r => .root r) h
      · exact ⟨reach_mono keep (mem x hx).1, (mem x hx).2⟩
  obtain ⟨xs, len, distinct, mem⟩ := charged
  rw [← len]
  exact distinct.length_le_of_subset fun {j} h =>
    cover j (reach_mono run.sound (mem j h).1) (mem j h).2

/-! ## Body inspections across method discovery

Each reader here has one fixed selected target. Queries can be interleaved
arbitrarily. An outside target joins the next group, a pending target
continues to block, and publication lets the reader finish. A change of
component or of selection invalidates this model. Replaying an edge is a
query but does not inspect the body. The bound does not count SCC passes. -/
namespace Wait

inductive Phase where
  | outside
  | pending
  | published

/-- A reader may first be seen at any phase. Discovery and completion
    are not retried. Unpublished targets can be polled arbitrarily often. -/
def Allows : Option Phase → Phase → Prop
  | none, _ => True
  | some .outside, .pending | some .outside, .published => True
  | some .pending, .pending | some .pending, .published => True
  | _, _ => False

def charge : Option Phase → Phase → Nat
  | some .pending, .pending => 0
  | _, _ => 1

private def remaining : Option Phase → Nat
  | none => 3
  | some .outside => 2
  | some .pending => 1
  | some .published => 0

private theorem progress (old : Option Phase) (p : Phase) (ok : Allows old p) :
    charge old p + remaining (some p) ≤ remaining old := by
  cases old with
  | none => cases p <;> decide
  | some q =>
    cases q <;> cases p <;> first | exact False.elim ok | decide

variable [DecidableEq α]

def record (seen : α → Option Phase) (i : α) (p : Phase) : α → Option Phase :=
  fun j => if i = j then some p else seen j

def Valid (pool : List α) : (α → Option Phase) → List (α × Phase) → Prop
  | _, [] => True
  | seen, (i, p) :: qs =>
      i ∈ pool ∧ Allows (seen i) p ∧ Valid pool (record seen i p) qs

def inspections : (α → Option Phase) → List (α × Phase) → Nat
  | _, [] => 0
  | seen, (i, p) :: qs => charge (seen i) p + inspections (record seen i p) qs

private def credit (seen : α → Option Phase) : List α → Nat
  | [] => 0
  | i :: is => remaining (seen i) + credit seen is

private theorem decrease (seen : α → Option Phase) (i : α) (p : Phase)
    (ok : Allows (seen i) p) (pool : List α) :
    credit (record seen i p) pool ≤ credit seen pool ∧
      (i ∈ pool → charge (seen i) p + credit (record seen i p) pool ≤ credit seen pool) := by
  have step := progress (seen i) p ok
  induction pool with
  | nil => simp [credit]
  | cons j js ih =>
    obtain ⟨drop, pay⟩ := ih
    simp only [credit]
    by_cases same : i = j
    · subst j
      have here : record seen i p i = some p := ite_eq_left rfl
      rw [here]
      constructor
      · omega
      · intro _
        omega
    · have away : record seen i p j = seen j := ite_eq_right same
      rw [away]
      constructor
      · exact Nat.add_le_add_left drop _
      · intro mem
        have tail := pay ((List.mem_cons.mp mem).resolve_left same)
        omega

private theorem inspections_le (pool : List α) (seen : α → Option Phase)
    (qs : List (α × Phase)) (ok : Valid pool seen qs) :
    inspections seen qs ≤ credit seen pool := by
  induction qs generalizing seen with
  | nil => exact Nat.zero_le _
  | cons query qs ih =>
    obtain ⟨i, p⟩ := query
    rw [Valid] at ok
    rw [inspections]
    exact Nat.le_trans (Nat.add_le_add_left (ih _ ok.2.2) _)
      ((decrease seen i p ok.2.1 pool).2 ok.1)

/-- Any finite list covering the readers suffices, even with duplicates. -/
theorem bound (pool : List α) (qs : List (α × Phase))
    (ok : Valid pool (fun _ => none) qs) :
    inspections (fun _ => none) qs ≤ 3 * pool.length := by
  have initial : credit (fun _ => none) pool = 3 * pool.length := by
    clear ok
    induction pool with
    | nil => rfl
    | cons i is ih =>
      rw [credit, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm 3 _
  exact initial ▸ inspections_le pool (fun _ => none) qs ok

end Wait

end Yulang.UnifiedInference.MethodDemand
