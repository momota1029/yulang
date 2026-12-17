import Yulang.FinishStep

/-!
# Termination and exact output of the first pass

There is no fuel argument to the loop. `complete` constructs a run
within the linear bound. `unique` transfers both its result and its
cost to every run of the same machine.
-/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor

open CSR (Buffer get)

/-- `x` is the output vector in Rust iteration order. -/
inductive Run (b : Buffer) : State → Nat → List Nat → Prop where
  | done {s} (h : step b s = none) : Run b s 0 s.out.reverse
  | next {s t k x} (h : step b s = some t) (tail : Run b t k x) : Run b s (k+1) x

variable {g : Graph} {b : Buffer} {s : State} {seen : Seen} {k l : Nat} {x y : List Nat}

theorem unique (h : Run b s k x) (other : Run b s l y) : k = l ∧ x = y := by
  induction h generalizing l y with
  | done last =>
    cases other with
    | done => exact ⟨rfl,rfl⟩
    | next h => simp [last] at h
  | next first _ ih =>
    cases other with
    | done h => simp [first] at h
    | next h rest =>
      rw [first] at h
      cases h
      exact ⟨congrArg Nat.succ (ih rest).1,(ih rest).2⟩

theorem complete (ok : Bounded g) (tab : Table g b) (rel : Sim g b seen s k) :
    ∃ l, l ≤ k ∧ Run b s l (result g b seen s k).reverse := by
  induction k generalizing seen s with
  | zero =>
    have paid := rel.enough
    unfold cost at paid
    have empty : read b s.todo = [] := List.length_eq_zero_iff.mp (by omega)
    have limit : fetch b s.todo = none := by
      rw [fetch_eq] at empty
      cases q : fetch b s.todo <;> simp [q] at empty ⊢
    exact ⟨0,Nat.le_refl _,by rw [result,empty,walk]; exact .done (by simp [step,limit])⟩
  | succ k ih =>
    cases f : fetch b s.todo with
    | none =>
      have empty : read b s.todo = [] := by rw [fetch_eq,f]
      rw [result,empty,walk]
      exact ⟨0,Nat.zero_le _,.done (by simp [step,f])⟩
    | some p =>
      obtain ⟨a,t⟩ := p
      obtain ⟨_,sim,same⟩ := simulation ok tab rel f
      obtain ⟨l,bound,rest⟩ := ih sim
      rw [same]
      exact ⟨l+1,Nat.succ_le_succ bound,.next (by simp [step,f]) rest⟩

def Pass (g : Graph) := Run (CSR.Rust.run g) (init g.size)

theorem total (ok : Bounded g) :
    ∃ k, k ≤ 2 * g.size + Local.arcCount g ∧ Pass g k (finish (reverse g)).reverse := by
  obtain ⟨l,bound,h⟩ := complete (reverse_bounded ok) (table_ok ok)
    (begin_sim _ _)
  refine ⟨l,Nat.le_trans bound (reverse_budget _),?_⟩
  simpa only [Pass,result,init,start,read,List.flatMap_nil,List.nil_append,finish,reverse_size]
    using h

theorem exact (ok : Bounded g) (done : Pass g k x) :
    k ≤ 2 * g.size + Local.arcCount g ∧ x.reverse = finish (reverse g) ∧
    x.Perm (List.range g.size) := by
  obtain ⟨_,bound,run⟩ := total ok
  obtain ⟨rfl,rfl⟩ := unique done run
  refine ⟨bound,List.reverse_reverse _,(List.reverse_perm _).trans ?_⟩
  have iso := finish_ok (reverse_bounded ok)
  rw [List.perm_ext_iff_of_nodup iso.distinct List.nodup_range]
  intro i
  rw [List.mem_range,← reverse_size g]
  exact ⟨iso.bounded i,iso.complete i⟩

/-- A frame already on the stack still has its return to perform.
Thus the proof of space usage needs no second set of DFS invariants. -/
def storage (s : State) := s.todo.dfs.length + s.out.length

theorem retained {r : State} (h : step b s = some r) : storage s ≤ storage r := by
  rcases s with ⟨flags,⟨_|⟨f,rest⟩,roots⟩,out⟩
  · cases roots with
    | nil => cases h
    | cons i tail =>
      simp only [step,fetch,Option.map_some,visit] at h
      split at h <;> cases h <;> simp [storage,descend]
  · simp only [step,fetch] at h
    split at h
    · simp only [Option.map_some,visit] at h
      split at h <;> cases h <;> simp [storage,descend] <;> omega
    · cases h; simp [storage,visit,Nat.add_assoc,Nat.add_comm 1]

theorem Run.space (done : Run b s k x) : storage s ≤ x.length := by
  induction done with
  | @done s h =>
    have empty : s.todo.dfs = [] := by
      rcases s with ⟨_,⟨frames,roots⟩,_⟩
      cases frames with
      | nil => rfl
      | cons f rest =>
        simp only [step,fetch] at h
        split at h <;> cases h
    simp [storage,empty]
  | next first _ ih => exact Nat.le_trans (retained first) ih

end Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor
