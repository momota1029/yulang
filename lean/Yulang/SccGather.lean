import Yulang.SccFinish

/-! The second stack marks at push time and enumerates at pop time.
A whole row is pushed left to right before descending. -/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju

open Sweep (Group Next extend)

private structure Queue where
  seen : Seen
  stack : List Nat

private def push (q : Queue) (j : Nat) : Queue :=
  if j ∈ q.seen then q else ⟨q.seen.insert j, j :: q.stack⟩

private def collect (g : Graph) : Nat → Queue → List Nat → Seen × List Nat
  | 0, q, acc => (q.seen, acc)
  | fuel+1, q, acc =>
    match q.stack with
    | [] => (q.seen, acc)
    | x :: rest =>
      let more := (next g x).foldl push ⟨q.seen, rest⟩
      collect g fuel more (x :: acc)

def gather (g : Graph) (seen : Seen) (i : Nat) : Seen × Group :=
  let (after, members) := collect g g.size ⟨seen.insert i, [i]⟩ []
  (after, ⟨i, members.reverse⟩)

variable {g : Graph} {done : Nat → Prop} {i j : Nat} {seen : Seen}
variable {q : Queue} {acc : List Nat}

/-- The current component contains exactly the newly marked vertices,
partitioned between queued and already enumerated members. -/
private structure Wave (g : Graph) (done : Nat → Prop) (i : Nat)
    (q : Queue) (acc : List Nat) : Prop where
  index : ∀ j, j ∈ q.seen ↔ done j ∨ j ∈ q.stack ++ acc
  fresh : ∀ j ∈ q.stack ++ acc, ¬done j
  reached : ∀ j ∈ q.stack ++ acc, Path g i j
  once : (q.stack ++ acc).Nodup

private theorem Wave.add (h : Wave g done i q acc) (path : Path g i j) :
    Wave g done i (push q j) acc ∧
    ∀ x, x ∈ (push q j).seen ↔ x ∈ q.seen ∨ x = j := by
  unfold Kosaraju.push
  split
  · rename_i present
    exact ⟨h, fun x => (or_iff_left_of_imp fun eq => eq.symm ▸ present).symm⟩
  · rename_i missing
    have absent : ¬(done j ∨ j ∈ q.stack ++ acc) := fun yes => missing ((h.index _).mpr yes)
    have prior := not_or.mp absent
    refine ⟨⟨?_, ?_, ?_, List.nodup_cons.mpr ⟨prior.2, h.once⟩⟩, ?_⟩
    · intro x
      simp [Std.HashSet.mem_insert, h.index, eq_comm (a := j), or_left_comm]
    · intro x mem
      cases mem with
      | head => exact prior.1
      | tail _ old => exact h.fresh _ old
    · intro x mem
      cases mem with
      | head => exact path
      | tail _ old => exact h.reached _ old
    · intro x
      simp [Std.HashSet.mem_insert, eq_comm (a := j), or_comm]

private theorem Wave.scan (h : Wave g done i q acc) (xs : List Nat)
    (paths : ∀ j ∈ xs, Path g i j) :
    Wave g done i (xs.foldl push q) acc ∧
    ∀ x, x ∈ (xs.foldl push q).seen ↔ x ∈ q.seen ∨ x ∈ xs := by
  induction xs generalizing q with
  | nil => exact ⟨h, by simp⟩
  | cons j rest ih =>
    obtain ⟨nextWave, index⟩ := h.add (paths j (.head _))
    obtain ⟨final, added⟩ := ih nextWave (fun x m => paths x (.tail _ m))
    exact ⟨final, fun x => by rw [List.foldl_cons, added, index, List.mem_cons, or_assoc]⟩

private theorem Wave.pop {x : Nat} {rest : List Nat}
    (h : Wave g done i ⟨seen, x :: rest⟩ acc) : Wave g done i ⟨seen, rest⟩ (x :: acc) := by
  have same : (rest ++ x :: acc).Perm ((x :: rest) ++ acc) := List.perm_middle
  exact ⟨fun j => (h.index j).trans (or_congr Iff.rfl same.mem_iff.symm),
    fun j m => h.fresh _ (same.mem_iff.mp m), fun j m => h.reached _ (same.mem_iff.mp m),
    same.nodup_iff.mpr h.once⟩

private structure Inv (g : Graph) (done : Nat → Prop) (i : Nat)
    (q : Queue) (acc : List Nat) : Prop extends Wave g done i q acc where
  leader : i ∈ q.seen
  explored : ∀ x ∈ acc, ∀ y ∈ next g x, y ∈ q.seen

private theorem Inv.step {x : Nat} {rest : List Nat}
    (h : Inv g done i ⟨seen, x :: rest⟩ acc) :
    Inv g done i ((next g x).foldl push ⟨seen, rest⟩) (x :: acc) := by
  have path : Path g i x := h.reached x (.head _)
  obtain ⟨wave, seenMore⟩ := h.toWave.pop.scan (next g x) (fun _ edge => .step path edge)
  refine ⟨wave, (seenMore i).mpr (.inl h.leader), ?_⟩
  intro a m b edge
  apply (seenMore b).mpr
  cases m with
  | head => exact .inr edge
  | tail _ prev => exact .inl (h.explored _ prev _ edge)

private theorem collect_ok (valid : Bounded g) (hi : i < g.size) (fuel : Nat)
    (h : Inv g done i q acc) (enough : g.size ≤ fuel + acc.length) :
    let result := collect g fuel q acc
    Inv g done i ⟨result.1, []⟩ result.2 := by
  induction fuel generalizing q acc with
  | zero =>
    have all : q.stack ++ acc ⊆ List.range g.size :=
      fun {_} m => List.mem_range.mpr ((h.reached _ m).lt valid hi)
    have total := h.once.length_le_of_subset all
    rw [List.length_range, List.length_append] at total
    have empty : q.stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [collect]
    simpa only [← empty] using h
  | succ fuel ih =>
    obtain ⟨seen, stack⟩ := q
    cases stack with
    | nil => exact h
    | cons x xs =>
      exact ih h.step (by rw [List.length_cons]; omega)

/-- Closed components cannot lead the next search to new vertices. -/
def Closed (g : Graph) (done : Nat → Prop) :=
  ∀ a b, done a → Path g a b → done b

def Aligned (done : Nat → Prop) (seen : Seen) := ∀ i, i ∈ seen ↔ done i

theorem gather_ok (valid : Bounded g) (aligned : Aligned done seen)
    (closed : Closed g done) (hi : i < g.size) (fresh : i ∉ seen)
    (first : ∀ j, Path g i j → done j ∨ Mutual g i j) :
    let result := gather g seen i
    Next g done result.2 ∧ Aligned (extend done result.2) result.1 ∧
      Closed g (extend done result.2) := by
  have new : ¬done i := fun old => fresh ((aligned _).mpr old)
  have start : Inv g done i ⟨seen.insert i, [i]⟩ [] := by
    refine ⟨⟨?_, ?_, ?_, by simp⟩, by simp, by simp⟩
    · intro j
      simp [Std.HashSet.mem_insert, aligned j, or_comm, eq_comm (a := i)]
    · simpa using new
    · simpa using (Path.start : Path g i i)
  have result := collect_ok valid hi g.size start (by simp)
  unfold gather
  generalize collect g g.size ⟨seen.insert i, [i]⟩ [] = found at *
  obtain ⟨after, xs⟩ := found
  change Inv g done i ⟨after, []⟩ xs at result
  have after_ok (j) : j ∈ after ↔ done j ∨ j ∈ xs := result.index j
  have stays (a b) (hit : a ∈ after) (p : Path g a b) : b ∈ after := by
    induction p with
    | start => exact hit
    | step _ edge ih =>
      rcases (after_ok _).mp ih with old | mem
      · exact (after_ok _).mpr (.inl (closed _ _ old (.step .start edge)))
      · exact result.explored _ mem _ edge
  have aligned' : Aligned (extend done ⟨i, xs.reverse⟩) after := by
    intro j
    simp [after_ok, extend]
  refine ⟨⟨hi, new, ?_, (List.reverse_perm xs).symm.nodup result.once, ?_⟩, aligned', ?_⟩
  · intro j
    change j ∈ xs.reverse ↔ Mutual g i j
    rw [List.mem_reverse]
    constructor
    · intro m
      exact (first j (result.reached _ m)).resolve_left (result.fresh _ m)
    · intro m
      exact ((after_ok _).mp (stays i _ result.leader m.1)).resolve_left
        (fun old => new (closed _ _ old m.2))
  · intro a mem b edge outside
    have hit := result.explored a (List.mem_reverse.mp mem) b edge
    exact ((aligned' _).mp hit).resolve_right outside
  · intro a b ha path
    exact (aligned' b).mp (stays a b ((aligned' a).mpr ha) path)

end Yulang.UnifiedInference.SccProjection.Kosaraju
