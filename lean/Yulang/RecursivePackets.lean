import Std

/-!
# Recursive returns of heterogeneous sequences (§4.7, §6.5)

An expression can emit a fresh packet, forward the rows returned by a
recursive call, concatenate runs or select a branch. On this fragment a
call contributes no *new* decoder. The least table closed under one body
step already covers every completed finite recursion, including any
number of calls on either side of a constructor.

Tags identify the original payload recipes. Choices are independent in
this abstraction. A concrete test may restrict the possible choices,
and so use fewer tags. The converse about reachability assumes at least
one finite return. The proof excludes consumers that inspect a recursive
packet before returning it, as well as register allocation and VM code.
-/
namespace Yulang.RecursivePackets

inductive Body where
  | empty
  | emit (tag : Nat)
  | call
  | append (left right : Body)
  | choose (left right : Body)
  deriving DecidableEq, Repr

/-- One step with the recursive occurrences interpreted by a table. -/
def step (table : List Nat) : Body → List Nat
  | .empty => []
  | .emit k => [k]
  | .call => table
  | .append x y | .choose x y => step table x ++ step table y

def Closed (root : Body) (table : List Nat) := step table root ⊆ table

theorem step_in (body : Body) (table : List Nat) (k : Nat) :
    k ∈ step [] body → k ∈ step table body := by
  induction body <;> simp [step] <;> grind

theorem step_out (body : Body) (table : List Nat) (k : Nat) :
    k ∈ step table body → k ∈ step [] body ∨ k ∈ table := by
  induction body <;> simp [step] <;> grind

theorem closed_iff (body : Body) (table : List Nat) :
    Closed body table ↔ step [] body ⊆ table := by
  constructor
  · exact fun h k hk => h (step_in body table k hk)
  · exact fun h k hk => (step_out body table k hk).elim (fun x => h x) id

theorem least (body : Body) :
    Closed body (step [] body) ∧ ∀ table, Closed body table → step [] body ⊆ table :=
  ⟨(closed_iff _ _).2 (fun _ h => h), fun t => (closed_iff body t).1⟩

/-- Tags in the order observed after one finite evaluation. -/
inductive Returns (root : Body) : Body → List Nat → Prop
  | empty : Returns root .empty []
  | emit (k) : Returns root (.emit k) [k]
  | call : Returns root root xs → Returns root .call xs
  | append : Returns root x xs → Returns root y ys → Returns root (.append x y) (xs ++ ys)
  | left : Returns root x xs → Returns root (.choose x y) xs
  | right : Returns root y ys → Returns root (.choose x y) ys

variable {root body : Body} {table xs : List Nat}

theorem step_covers (closed : Closed root table) (h : Returns root body xs) :
    xs ⊆ step table body := by
  induction h with
  | empty | emit => exact fun _ h => h
  | call _ ih => exact fun _ h => closed (ih h)
  | append _ _ ih jh =>
    intro k hk
    exact List.mem_append.mpr ((List.mem_append.mp hk).imp (fun x => ih x) (fun x => jh x))
  | left _ ih => exact fun _ h => List.mem_append.mpr (.inl (ih h))
  | right _ ih => exact fun _ h => List.mem_append.mpr (.inr (ih h))

theorem safe (h : Returns root root xs) : xs ⊆ step [] root := by
  have closed := (least root).1
  exact fun _ hk => closed (step_covers closed h hk)

theorem productive (done : ∃ rows, Returns root root rows) (body : Body) :
    ∃ rows, Returns root body rows := by
  induction body with
  | empty => exact ⟨_, .empty⟩
  | emit k => exact ⟨_, .emit k⟩
  | call =>
    obtain ⟨xs, h⟩ := done
    exact ⟨xs, .call h⟩
  | append x y ih jh =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, g⟩ := jh
    exact ⟨_, .append h g⟩
  | choose x y ih _ =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .left h⟩

theorem witness (done : ∃ rows, Returns root root rows) (body : Body) (k : Nat)
    (hk : k ∈ step [] body) : ∃ rows, Returns root body rows ∧ k ∈ rows := by
  induction body with
  | empty | call => simp [step] at hk
  | emit i => exact ⟨_, .emit i, hk⟩
  | append x y ih jh =>
    rcases List.mem_append.mp hk with left | right
    · obtain ⟨_, p, h⟩ := ih left
      obtain ⟨_, q⟩ := productive done y
      exact ⟨_, .append p q, List.mem_append.mpr (.inl h)⟩
    · obtain ⟨_, p⟩ := productive done x
      obtain ⟨_, q, h⟩ := jh right
      exact ⟨_, .append p q, List.mem_append.mpr (.inr h)⟩
  | choose x y ih jh =>
    rcases List.mem_append.mp hk with left | right
    · obtain ⟨_, p, h⟩ := ih left
      exact ⟨_, .left p, h⟩
    · obtain ⟨_, q, h⟩ := jh right
      exact ⟨_, .right q, h⟩

theorem exact_iff (done : ∃ rows, Returns root root rows) (table : List Nat) :
    Closed root table ↔ ∀ rows, Returns root root rows → rows ⊆ table := by
  rw [closed_iff]
  constructor
  · exact fun h _ run _ hk => h (safe run hk)
  · intro h k hk
    obtain ⟨rows, run, tag⟩ := witness done root k hk
    exact h rows run tag

theorem no_emission {rows} (h : Returns (.choose .empty .call) (.choose .empty .call) rows) :
    rows = [] := by
  have no := safe h
  cases rows <;> simp_all [step]

theorem tree (k : Nat) :
    Closed (.choose .empty (.append (.append .call (.emit k)) .call)) [k] := by
  simp [closed_iff, step]

namespace Replay

def check (root : Body) (table : List Nat) :=
  decide table.Nodup && (step [] root).all (· ∈ table) && table.all (· ∈ step [] root)

theorem check_iff (root : Body) (table : List Nat) :
    check root table = true ↔ table.Nodup ∧ Closed root table ∧
      ∀ other, Closed root other → table ⊆ other := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, closed_iff]
  constructor
  · rintro ⟨⟨distinct, covers⟩, minimal⟩
    exact ⟨distinct, fun k h => covers k h, fun _ h k hk => h (minimal k hk)⟩
  · rintro ⟨distinct, covers, minimal⟩
    exact ⟨⟨distinct, fun _ h => covers h⟩, fun _ h => minimal _ (fun _ h => h) h⟩

end Replay

end Yulang.RecursivePackets
