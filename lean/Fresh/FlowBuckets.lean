import Fresh.FlowComponents

/-! Schedule edges by source component. Numbering the sinks first lets us
    drain the buckets in descending order without comparing pairs of edges. -/
namespace Fresh.FlowBuckets
open Components (Graph)
open Mono (Index)

abbrev Table := Index Graph

def row (t : Table) (i : Nat) : Graph := (t.read i).getD []

def put (t : Table) (i : Nat) (e : Nat × Nat) :=
  t.write i (e :: row t i)

def build (rank : Nat → Nat) : Graph → Table
  | [] => .empty
  | e::es => put (build rank es) (rank e.1) e

def drain (t : Table) : Nat → Graph
  | 0 => []
  | n+1 => row t n ++ drain t n

def schedule (rank : Nat → Nat) (g : Graph) :=
  drain (build rank g) (3 * g.length)

theorem skip (t i e n) (h : n ≤ i) : drain (put t i e) n = drain t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drain,drain,ih (by omega)]
    have ne : n ≠ i := by omega
    simp [row,put,ne]

theorem insert (t i e n) (h : i < n) :
    (drain (put t i e) n).Perm (e :: drain t n) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [drain,drain]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · subst n
      rw [skip _ _ _ _ (Nat.le_refl _)]
      rw [show row (put t i e) i = e :: row t i by simp [put,row]]
      exact .refl _
    have eq : n ≠ i := (Nat.ne_of_lt lt).symm
    have other : row (put t i e) n = row t n := by simp [row,put,eq]
    rw [other]
    exact ((ih lt).append_left _).trans List.perm_middle

theorem perm (rank : Nat → Nat) (g : Graph) (n : Nat)
    (small : ∀ e ∈ g, rank e.1 < n) : (drain (build rank g) n).Perm g := by
  induction g with
  | nil =>
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [drain,show row (build rank []) n = [] by rfl,List.nil_append]
      exact ih (by simp)
  | cons e es ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp small
    exact (insert _ _ _ _ h).trans ((ih tail).cons _)

theorem placed (rank : Nat → Nat) (g : Graph) (n) :
    ∀ e ∈ row (build rank g) n, rank e.1 = n := by
  induction g with
  | nil => simp [build,row]
  | cons a l ih =>
    by_cases eq : n = rank a.1
    · subst n
      rw [build,show row (put (build rank l) (rank a.1) a) (rank a.1) =
        a :: row (build rank l) (rank a.1) by simp [row,put]]
      exact List.forall_mem_cons.mpr ⟨rfl,ih⟩
    simpa [build,put,row,eq] using ih

theorem ordered (rank : Nat → Nat) (g : Graph) (n : Nat) :
    let es := drain (build rank g) n
    (∀ e ∈ es, rank e.1 < n) ∧ es.Pairwise (fun a b => rank b.1 ≤ rank a.1) := by
  induction n with
  | zero => simp [drain]
  | succ n ih =>
    obtain ⟨low,sorted⟩ := ih
    have same := placed rank g n
    have ties : ∀ ys : Graph, (∀ e ∈ ys, rank e.1 = n) →
        ys.Pairwise (fun a b => rank b.1 ≤ rank a.1) := by
      intro ys
      induction ys with
      | nil => exact fun _ => .nil
      | cons a l step =>
        intro h
        obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp h
        exact .cons (fun b m => by simp only [eq,tail b m,Nat.le_refl]) (step tail)
    rw [drain]
    refine ⟨?_,List.pairwise_append.mpr ⟨ties _ same,sorted,?_⟩⟩
    · intro e h
      rcases List.mem_append.mp h with m|m
      · rw [same e m]; exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (low _ m)
    · intro a ha b hb
      rw [same _ ha]
      exact Nat.le_of_lt (low _ hb)

end Fresh.FlowBuckets
