import Yulang.SccLocalCollapse

/-! Eliminate empty and single-exit components in dependency order.

The input is the original array of predecessor lists. Unprocessed
vertices have no active output. Consequently an edge inside the current
component needs no explicit comparison, and every external edge sees its
final destination. Repeated occurrences of one destination count once.
No sorting or hash lookup is needed to decide a redirect. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

structure Group where
  leader : Nat
  members : List Nat

/-- A proposed component. Only the proof mentions paths. -/
structure Next (g : Graph) (done : Nat → Prop) (a : Group) : Prop where
  bound : a.leader < g.size
  fresh : ¬ done a.leader
  exact : ∀ i, i ∈ a.members ↔ Mutual g a.leader i
  once : a.members.Nodup
  dependencies : ∀ i ∈ a.members, ∀ j ∈ next g i, j ∉ a.members → done j

def extend (done : Nat → Prop) (a : Group) (i : Nat) := done i ∨ i ∈ a.members

/-- The schedule is in the same order as Rust's `partition.members`. -/
inductive Schedule (g : Graph) : (Nat → Prop) → List Group → Prop where
  | complete (all : ∀ i, i < g.size → done i) : Schedule g done []
  | more {a : Group} (ok : Next g done a) (rest : Schedule g (extend done a) as) :
      Schedule g done (a :: as)

structure Result where
  root : Nat
  live : Bool
  edges : List Nat
  deriving DecidableEq, Repr

/-- A seed cannot move to a different component, even if there is just
one exit. A retained node stores the original list of exits, including
multiplicity. The final adjacency table may coalesce duplicate edges. -/
def choose (leader : Nat) (seeded : Bool) (xs : List Nat) : Result :=
  if seeded then ⟨leader, true, xs⟩ else
    match xs with
    | [] => ⟨leader, false, []⟩
    | j :: rest =>
      if rest.all (· == j) then ⟨j, true, []⟩ else ⟨leader, true, xs⟩

/-- These alternatives classify the observable behavior even when a
producer enumerates the exits in a different order. -/
inductive Decision (leader : Nat) (seeded : Bool) (xs : List Nat) : Result → Prop where
  | empty (off : seeded = false) (none : xs = []) : Decision leader seeded xs ⟨leader,false,[]⟩
  | alias (off : seeded = false) (only : ∀ j, j ∈ xs ↔ root = j) :
      Decision leader seeded xs ⟨root,true,[]⟩
  | keep : Decision leader seeded xs ⟨leader,true,xs⟩

theorem choose_spec (leader : Nat) (seeded : Bool) (xs : List Nat) :
    Decision leader seeded xs (choose leader seeded xs) := by
  cases seeded
  · cases xs with
    | nil => exact .empty rfl rfl
    | cons a xs =>
      simp only [choose, Bool.false_eq_true, ite_false]
      split
      · rename_i same
        refine .alias rfl (fun j => ⟨?_, fun h => h ▸ List.mem_cons_self⟩)
        intro mem
        rcases List.mem_cons.mp mem with rfl | later
        · rfl
        · exact (beq_iff_eq.mp (List.all_eq_true.mp same _ later)).symm
      · exact .keep
  · exact .keep

structure State where
  roots : Array Nat
  active : Array Bool
  out : Graph

def initial (n : Nat) : State :=
  ⟨Array.range n, Array.replicate n false, Array.replicate n []⟩

def State.trace (s : State) (g : Graph) (seeds : List Nat) : Trace :=
  ⟨g, seeds, s.roots, s.out⟩

abbrev State.root (s : State) := Components.read s.roots

def State.live (s : State) (i : Nat) := s.active[i]?.getD false

def State.read (s : State) (i : Nat) : Option Nat :=
  if s.live i then some (s.root i) else none

def exits (g : Graph) (s : State) (a : Group) : List Nat :=
  a.members.flatMap fun i => (next g i).filterMap s.read

def mark {α : Type} (t : Array α) (xs : List Nat) (v : α) :=
  xs.foldl (fun arr i => arr.setIfInBounds i v) t

def State.install (s : State) (a : Group) (r : Result) : State :=
  ⟨mark s.roots a.members r.root, mark s.active a.members r.live,
   s.out.setIfInBounds a.leader r.edges⟩

def flag (mask : Array Bool) (a : Group) := a.members.any (fun i => mask[i]?.getD false)

def step (g : Graph) (mask : Array Bool) (s : State) (a : Group) :=
  s.install a (choose a.leader (flag mask a) (exits g s a))

def reduce (g : Graph) (seeds : List Nat) (groups : List Group) : Trace :=
  let mask := mark (Array.replicate g.size false) seeds true
  (groups.foldl (step g mask) (initial g.size)).trace g seeds

theorem mark_spec {α : Type} (t : Array α) (xs : List Nat) (v : α) :
    (mark t xs v).size = t.size ∧
    ∀ i, (mark t xs v)[i]? = if i ∈ xs ∧ i < t.size then some v else t[i]? := by
  induction xs generalizing t with
  | nil => simp [mark]
  | cons x xs ih =>
    obtain ⟨size, atIndex⟩ := ih (t.setIfInBounds x v)
    refine ⟨size.trans Array.size_setIfInBounds, ?_⟩
    intro i
    rw [show mark t (x :: xs) v = mark (t.setIfInBounds x v) xs v from rfl,
      atIndex, Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hi : i < t.size
    · by_cases eq : x = i
      · subst i; simp [hi]
      · simp [hi, eq, Ne.symm eq]
    · by_cases eq : x = i
      · subst i; simp [hi]
      · simp [hi, eq]

theorem mem_exits {g : Graph} {s : State} {a : Group} {b : Nat} :
    b ∈ exits g s a ↔
      ∃ i ∈ a.members, ∃ j ∈ next g i, s.live j = true ∧ s.root j = b := by
  simp [exits, List.mem_flatMap, List.mem_filterMap, State.read]

theorem seeded {g : Graph} {done : Nat → Prop} {a : Group} {ss : List Nat}
    (valid : Bounded g) (ok : Next g done a) :
    flag (mark (Array.replicate g.size false) ss true) a = true ↔ ∃ i ∈ a.members, i ∈ ss := by
  rw [flag, List.any_eq_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro mem
  have lt := ((ok.exact i).mp mem).1.lt valid ok.bound
  rw [(mark_spec ..).2, Array.size_replicate, Array.getElem?_replicate]
  by_cases seed : i ∈ ss <;> simp [lt, seed]

end Yulang.UnifiedInference.SccProjection.Sweep
