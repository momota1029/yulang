import Goal.SubtypeWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteLowerGraph

/-- An ordinary variable graph with closed lower/upper/argument bounds.
No variable occurs inside an attached ground type. This deliberately
does not claim to parse arbitrary emitted higher-order constraints. -/
structure Problem (n : Nat) where
  links : List (Fin n × Fin n)
  lower : List (Fin n × MonoTy)
  upper : List (Fin n × MonoTy)
  demands : List (Fin n × Demand)

structure Model {n : Nat} (p : Problem n) (a : Fin n → MonoTy) : Prop where
  link : ∀ ij ∈ p.links, Subtype (a ij.1) (a ij.2)
  seed : ∀ it ∈ p.lower, Subtype it.2 (a it.1)
  ceiling : ∀ it ∈ p.upper, Subtype (a it.1) it.2
  need : ∀ it ∈ p.demands, Accepts CastTable.empty (a it.1) it.2

/-- One non-destructive propagation pass. The whole prior row is a
vector, so reading it never recursively rebuilds earlier rows. -/
def propagate {n : Nat} (p : Problem n) (before : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun j => before[j.val] ||
    p.links.any (fun e => e.2.val == j.val && before[e.1.val])

def reachVector {n : Nat} (p : Problem n) (origin : Fin n) : Nat → Vector Bool n
  | 0 => Vector.ofFn fun j => origin.val == j.val
  | steps+1 => propagate p (reachVector p origin steps)

def reached {n : Nat} (p : Problem n) (steps : Nat) (i j : Fin n) : Bool :=
  (reachVector p i steps)[j.val]

theorem reaches_self {n : Nat} (p : Problem n) (steps : Nat) (i : Fin n) :
    reached p steps i i = true := by
  induction steps with
  | zero => simp [reached,reachVector]
  | succ k ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn]
    have old : (reachVector p i k)[i.val] = true := ih
    simp [old]

theorem reach_preserves {n : Nat} (p : Problem n) (steps : Nat) (a : Fin n → MonoTy)
    (sound : ∀ ij ∈ p.links, Subtype (a ij.1) (a ij.2))
    (i j : Fin n) (found : reached p steps i j = true) : Subtype (a i) (a j) := by
  induction steps generalizing j with
  | zero =>
    have equal : i.val=j.val := by simpa [reached,reachVector] using found
    rw [Fin.ext equal]
    exact Order.subtype_refl _
  | succ k ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn] at found
    rcases Bool.or_eq_true_iff.mp found with prior | step
    · exact ih j prior
    · obtain ⟨edge,written,yes⟩ := List.any_eq_true.mp step
      obtain ⟨head,left⟩ := Bool.and_eq_true_iff.mp yes
      have same : edge.2=j := Fin.ext (beq_iff_eq.mp head)
      exact Order.subtype_trans (ih edge.1 left) (same ▸ sound edge written)

/-- Certify that the finite computed rows are closed under *all* original
edges. A false result is only an inconclusive stopping budget. -/
def closed {n : Nat} (p : Problem n) (steps : Nat) : Bool :=
  (List.finRange n).all (fun i =>
    p.links.all (fun e => !reached p steps i e.1 || reached p steps i e.2))

theorem reaches_after_edge {n : Nat} (p : Problem n) (steps : Nat)
    (fixed : closed p steps = true) (i : Fin n) (e : Fin n × Fin n)
    (written : e ∈ p.links) (before : reached p steps i e.1 = true) :
    reached p steps i e.2 = true := by
  have things := List.all_eq_true.mp fixed i (by simp)
  have flag := List.all_eq_true.mp things e written
  simpa [before] using flag

theorem step_keeps {n : Nat} (p : Problem n) (k : Nat) (i j : Fin n)
    (seen : reached p k i j = true) : reached p (k+1) i j = true := by
  simpa only [reached,reachVector,propagate,Vector.getElem_ofFn] using
    (Bool.or_eq_true_iff.mpr (.inl seen) :
      ((reachVector p i k)[j.val] || p.links.any
        (fun e => e.2.val == j.val && (reachVector p i k)[e.1.val])) = true)

theorem step_takes_link {n : Nat} (p : Problem n) (k : Nat) (i : Fin n) (e : Fin n × Fin n)
    (used : e ∈ p.links) (seen : reached p k i e.1 = true) :
    reached p (k+1) i e.2 = true := by
  simp only [reached,reachVector,propagate,Vector.getElem_ofFn]
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨e,used,Bool.and_eq_true_iff.mpr ⟨by simp,seen⟩⟩))

private theorem count_strict {α : Type} (old new : α → Bool) (items : List α)
    (monotone : ∀ x ∈ items, old x = true → new x = true)
    (gain : ∃ x ∈ items, old x = false ∧ new x = true) :
    items.countP old < items.countP new := by
  induction items with
  | nil => simp at gain
  | cons a tail ih =>
    have persist : ∀ x ∈ tail, old x = true → new x = true :=
      fun x hx => monotone x (List.mem_cons_of_mem _ hx)
    obtain ⟨x,used,absent,present⟩ := gain
    rcases List.mem_cons.mp used with here | deeper
    · subst x
      rw [List.countP_cons_of_neg (by simp [absent]),List.countP_cons_of_pos present]
      exact Nat.lt_succ_of_le (List.countP_mono_left persist)
    · have strict := ih persist ⟨x,deeper,absent,present⟩
      rw [List.countP_cons,List.countP_cons]
      cases aOld : old a <;> cases aNew : new a <;> simp <;> try omega
      have impossible := monotone a List.mem_cons_self aOld
      simp [aNew] at impossible

private def reachCount {n : Nat} (p : Problem n) (k : Nat) (i : Fin n) : Nat :=
  (List.finRange n).countP (fun j => reached p k i j)

private theorem grow_if_new {n : Nat} (p : Problem n) (k : Nat) (i : Fin n)
    (new : reachVector p i (k+1) ≠ reachVector p i k) :
    reachCount p k i < reachCount p (k+1) i := by
  apply count_strict
  · intro j _ old
    exact step_keeps p k i j old
  · have gain : ∃ j : Fin n, reached p k i j = false ∧ reached p (k+1) i j = true := by
      apply Classical.byContradiction
      intro no
      apply new
      apply Vector.ext
      intro j valid
      let v : Fin n := ⟨j,valid⟩
      change reached p (k+1) i v = reached p k i v
      have good := step_keeps p k i v
      cases old : reached p k i v <;> cases current : reached p (k+1) i v <;> try rfl
      · exact False.elim (no ⟨v,old,current⟩)
      · have impossible := good old
        simp [current] at impossible
    obtain ⟨j,first,now⟩ := gain
    exact ⟨j,by simp,first,now⟩

private theorem count_if_not_stable {n : Nat} (p : Problem n) (k : Nat) (i : Fin n)
    (changed : reachVector p i (k+1) ≠ reachVector p i k) :
    k+1 ≤ reachCount p (k+1) i := by
  induction k with
  | zero =>
    have bigger := grow_if_new p 0 i changed
    omega
  | succ k ih =>
    have prev : reachVector p i (k+1) ≠ reachVector p i k := by
      intro unchanged
      apply changed
      change propagate p (reachVector p i (k+1)) = reachVector p i (k+1)
      exact (congrArg (propagate p) unchanged).trans rfl
    have old := ih prev
    have next := grow_if_new p (k+1) i changed
    omega

theorem stabilized {n : Nat} (p : Problem n) (i : Fin n) :
    reachVector p i (n+1) = reachVector p i n := by
  apply Classical.byContradiction
  intro changeHere
  have larger := count_if_not_stable p n i changeHere
  have limited : reachCount p (n+1) i ≤ n := by
    simpa [reachCount] using
      (List.countP_le_length (p := fun j => reached p (n+1) i j) (l := List.finRange n))
  omega

/-- Every row closes within the number of slots, even with cycles. A
non-fixed row would gain one of finitely many Boolean positions at each
preceding step. No infinite hypothesis about a graph is needed. -/
theorem closes_at_slots {n : Nat} (p : Problem n) : closed p n = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro e written
  by_cases before : reached p n i e.1 = true
  · have seen := step_takes_link p n i e written before
    have old : reached p n i e.2 = true := by
      simpa only [reached,stabilized p i] using seen
    simp [before,old]
  · cases flag : reached p n i e.1 <;> simp_all

/-- Compare raw natural slot IDs; the bundled Fin order instance brings
classical proofs into terms even when used only for its Boolean equality. -/
def slotContains {n : Nat} (seen : List (Fin n)) (i : Fin n) : Bool :=
  seen.any (fun k => k.val == i.val)

private theorem slotContains_iff {n : Nat} {seen : List (Fin n)} {i : Fin n} :
    slotContains seen i = true ↔ i ∈ seen := by
  unfold slotContains
  constructor
  · intro hit
    obtain ⟨k,there,same⟩ := List.any_eq_true.mp hit
    exact Fin.ext (beq_iff_eq.mp same) ▸ there
  · intro there
    exact List.any_eq_true.mpr ⟨i,there,by simp⟩

private theorem partition_size {A : Type} (xs : List A) (p : A → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases hit : p x <;> simp [List.filter,hit] <;> omega

namespace ExplicitClosure

variable {α : Type} (has : List α → α → Bool)

/-- Transitions are consumed precisely when their source has arrived. This
strict decrease is independent of whether their target is new. Parallel
edges, cycles and duplicate points are therefore harmless. -/
private theorem drops (pending : List (α × α)) (seen : List α)
    (fires : (pending.filter (fun e => has seen e.1)).isEmpty ≠ true) :
    (pending.filter (fun e => !has seen e.1)).length < pending.length := by
  have positive : 0 < (pending.filter (fun e => has seen e.1)).length := by
    cases h : pending.filter (fun e => has seen e.1) with
    | nil =>
      apply False.elim (fires _)
      rw [h]
      rfl
    | cons e rest => exact Nat.zero_lt_succ _
  have splitLen := partition_size pending (fun e => has seen e.1)
  omega

private def fired (pending : List (α × α)) (seen : List α) :=
  pending.filter (fun e => has seen e.1)

private def stayed (pending : List (α × α)) (seen : List α) :=
  pending.filter (fun e => !has seen e.1)

def run (pending : List (α × α)) (seen : List α) : List α :=
  if _quiet : (fired has pending seen).isEmpty = true then seen
  else run (stayed has pending seen) (seen ++ (fired has pending seen).map Prod.snd)
termination_by pending.length
decreasing_by exact drops has pending seen _quiet

/-- Reference presentation with a numeric counter. It is not called by the
executable closure; equality below proves the change preserves even order
and multiplicity, not just the set of reached points. -/
def counted (fuel : Nat) (pending : List (α × α)) (seen : List α) : List α :=
  match fuel with
  | 0 => seen
  | k+1 =>
    if (fired has pending seen).isEmpty then seen
    else counted k (stayed has pending seen) (seen ++ (fired has pending seen).map Prod.snd)
termination_by structural fuel

theorem eq_counted (fuel : Nat) (pending : List (α × α)) (seen : List α)
    (enough : pending.length ≤ fuel) : run has pending seen = counted has fuel pending seen := by
  induction fuel generalizing pending seen with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,run,counted,fired]
  | succ f ih =>
    rw [run,counted]
    by_cases quiet : (fired has pending seen).isEmpty = true
    · rw [dite_eq_left quiet,ite_eq_left quiet]
    · rw [dite_eq_right quiet,ite_eq_right quiet]
      apply ih
      have smaller := drops has pending seen quiet
      change (stayed has pending seen).length < pending.length at smaller
      omega

theorem keeps (pending : List (α × α)) (seen : List α) : seen ⊆ run has pending seen := by
  intro i start
  rw [run]
  by_cases quiet : (fired has pending seen).isEmpty = true
  · rw [dite_eq_left quiet]
    exact start
  · rw [dite_eq_right quiet]
    have smaller := drops has pending seen quiet
    exact keeps _ _ (List.mem_append_left _ start)
termination_by pending.length

theorem sound (exactHas : ∀ seen x, has seen x = true ↔ x ∈ seen)
    (pending : List (α × α)) (seen : List α) (fact : α → Prop)
    (starts : ∀ x ∈ seen, fact x) (moves : ∀ e ∈ pending, fact e.1 → fact e.2) :
    ∀ x ∈ run has pending seen, fact x := by
  rw [run]
  by_cases quiet : (fired has pending seen).isEmpty = true
  · rw [dite_eq_left quiet]
    exact starts
  · rw [dite_eq_right quiet]
    have smaller := drops has pending seen quiet
    apply sound exactHas _ _ fact
    · intro x member
      rcases List.mem_append.mp member with before | after
      · exact starts x before
      · obtain ⟨e,used,rfl⟩ := List.mem_map.mp after
        obtain ⟨written,fired⟩ := List.mem_filter.mp used
        exact moves e written (starts e.1 ((exactHas _ _).mp fired))
    · exact fun e used => moves e (List.mem_filter.mp used).1
termination_by pending.length

theorem closed (exactHas : ∀ seen x, has seen x = true ↔ x ∈ seen)
    (pending : List (α × α)) (seen : List α) :
    ∀ e ∈ pending, e.1 ∈ run has pending seen → e.2 ∈ run has pending seen := by
  rw [run]
  by_cases quiet : (fired has pending seen).isEmpty = true
  · rw [dite_eq_left quiet]
    intro e authored before
    have would_take : e ∈ pending.filter (fun e => has seen e.1) :=
      List.mem_filter.mpr ⟨authored,(exactHas _ _).mpr before⟩
    change e ∈ fired has pending seen at would_take
    rw [List.isEmpty_iff.mp quiet] at would_take
    exact False.elim (List.not_mem_nil would_take)
  · rw [dite_eq_right quiet]
    have smaller := drops has pending seen quiet
    intro e authored before
    by_cases now : has seen e.1 = true
    · apply keeps
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨authored,now⟩,rfl⟩)
    · exact closed exactHas _ _ e
        (List.mem_filter.mpr ⟨authored, by simpa using now⟩) before
termination_by pending.length

end ExplicitClosure

abbrev sparseClose {n : Nat} := ExplicitClosure.counted (@slotContains n)

/-- The complete retained row uses no storage proportional to the
ambient number of slot IDs. Written parallel edges may give duplicate
entries, but each can contribute at most one entry. -/
theorem sparseClose_size {n : Nat} (fuel : Nat) (pending : List (Fin n × Fin n))
    (seen : List (Fin n)) :
    (sparseClose fuel pending seen).length ≤ seen.length + pending.length := by
  induction fuel generalizing pending seen with
  | zero =>
    simp only [sparseClose,ExplicitClosure.counted]
    omega
  | succ k ih =>
    simp only [sparseClose,ExplicitClosure.counted]
    split
    · omega
    · have cap := ih (pending.filter (fun e => !slotContains seen e.1))
        (seen ++ (pending.filter (fun e => slotContains seen e.1)).map Prod.snd)
      simp only [List.length_append,List.length_map] at cap
      change (sparseClose k (pending.filter (fun e => !slotContains seen e.1))
        (seen ++ (pending.filter (fun e => slotContains seen e.1)).map Prod.snd)).length ≤ _
      have splitLen := partition_size pending (fun e => slotContains seen e.1)
      omega

private theorem dense_in_sealed {n : Nat} (p : Problem n) (i : Fin n)
    (row : List (Fin n)) (origin : i ∈ row)
    (sealed : ∀ e ∈ p.links, e.1 ∈ row → e.2 ∈ row) (k : Nat) (j : Fin n)
    (reach : reached p k i j = true) : j ∈ row := by
  induction k generalizing j with
  | zero =>
    have equal : i.val = j.val := by simpa [reached,reachVector] using reach
    exact (Fin.ext equal) ▸ origin
  | succ k ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn] at reach
    rcases Bool.or_eq_true_iff.mp reach with old | new
    · exact ih _ old
    · obtain ⟨e,used,test⟩ := List.any_eq_true.mp new
      obtain ⟨which,prior⟩ := Bool.and_eq_true_iff.mp test
      exact (Fin.ext (beq_iff_eq.mp which)) ▸ sealed e used (ih _ prior)

/-- Extensional match to the previously verified dense closure, for
every finite graph, including duplicates, isolated slots and cycles. -/
def sparseRow {n : Nat} (p : Problem n) (i : Fin n) : List (Fin n) :=
  ExplicitClosure.run slotContains p.links [i]

theorem sparse_row_exact_list {n : Nat} (p : Problem n) (i : Fin n) :
    sparseRow p i = sparseClose p.links.length p.links [i] :=
  ExplicitClosure.eq_counted _ _ _ _ (Nat.le_refl _)

def sparseReached {n : Nat} (p : Problem n) (i j : Fin n) : Bool :=
  slotContains (sparseRow p i) j

theorem sparseReached_eq {n : Nat} (p : Problem n) (i j : Fin n) :
    sparseReached p i j = reached p n i j := by
  apply Bool.eq_iff_iff.mpr
  rw [sparseReached,sparseRow,slotContains_iff]
  constructor
  · apply ExplicitClosure.sound slotContains (fun _ _ => slotContains_iff)
      p.links [i] (fun slot => reached p n i slot = true)
    · intro slot mem
      have same := List.mem_singleton.mp mem
      subst slot
      exact reaches_self p n i
    · exact fun e used => reaches_after_edge p n (closes_at_slots p) i e used
  · exact dense_in_sealed p i _
      (ExplicitClosure.keeps slotContains p.links [i] List.mem_cons_self)
      (ExplicitClosure.closed slotContains (fun _ _ => slotContains_iff) p.links [i]) n j

/-- Propagation works for any reflexive transitive relation. In
particular an empty-cast signed alias is not assumed to be an
all-cast subtype. -/
theorem reach_relation {n : Nat} (p : Problem n) (steps : Nat)
    (R : Fin n → Fin n → Prop) (refl : ∀ i, R i i)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (edges : ∀ e ∈ p.links, R e.1 e.2)
    (i j : Fin n) (found : reached p steps i j = true) : R i j := by
  induction steps generalizing j with
  | zero =>
    have equal : i.val = j.val := by simpa [reached,reachVector] using found
    rw [Fin.ext equal]
    exact refl _
  | succ k ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn] at found
    rcases Bool.or_eq_true_iff.mp found with prior | step
    · exact ih j prior
    · obtain ⟨edge,written,yes⟩ := List.any_eq_true.mp step
      obtain ⟨head,left⟩ := Bool.and_eq_true_iff.mp yes
      have same : edge.2 = j := Fin.ext (beq_iff_eq.mp head)
      exact trans (ih edge.1 left) (same ▸ edges edge written)

theorem reached_contains_tail {n : Nat} (p : Problem n) (i j : Fin n)
    (first : reached p n i j = true) (steps : Nat) (k : Fin n)
    (remaining : reached p steps j k = true) : reached p n i k = true := by
  induction steps generalizing k with
  | zero =>
    have equal : j.val = k.val := by simpa [reached,reachVector] using remaining
    exact Fin.ext equal ▸ first
  | succ depth ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn] at remaining
    rcases Bool.or_eq_true_iff.mp remaining with before | after
    · exact ih _ before
    · obtain ⟨e,used,passes⟩ := List.any_eq_true.mp after
      obtain ⟨there,past⟩ := Bool.and_eq_true_iff.mp passes
      have dst : e.2 = k := Fin.ext (beq_iff_eq.mp there)
      exact dst ▸ reaches_after_edge p n (closes_at_slots p) i e used (ih _ past)
def join : List MonoTy → MonoTy
  | [] => .never
  | x::xs => .union x (join xs)

theorem join_lub (xs : List MonoTy) (t : MonoTy) :
    Subtype (join xs) t ↔ ∀ x ∈ xs, Subtype x t := by
  induction xs with
  | nil => simp [join,Order.never_is_bottom]
  | cons x xs ih =>
    rw [join,Order.union_is_join,ih]
    exact ⟨fun ⟨head,tail⟩ y mem => (List.mem_cons.mp mem).elim
        (fun same => same ▸ head) (tail y),
      fun f => ⟨f x List.mem_cons_self, fun y h => f y (List.mem_cons_of_mem _ h)⟩⟩

theorem member_below_join (xs : List MonoTy) (x : MonoTy) (used : x ∈ xs) :
    Subtype x (join xs) := (join_lub xs (join xs)).mp (Order.subtype_refl _) x used

def seedTypes {n : Nat} (p : Problem n) (steps : Nat) (j : Fin n) : List MonoTy :=
  (p.lower.filter (fun e => reached p steps e.1 j)).map Prod.snd

def least {n : Nat} (p : Problem n) (steps : Nat) (j : Fin n) : MonoTy :=
  join (seedTypes p steps j)

theorem seeds_of_least {n : Nat} (p : Problem n) (steps : Nat)
    (edge : Fin n × MonoTy) (member : edge ∈ p.lower) :
    Subtype edge.2 (least p steps edge.1) := by
  apply member_below_join
  exact List.mem_map.mpr ⟨edge,List.mem_filter.mpr ⟨member,reaches_self p steps edge.1⟩,rfl⟩

theorem links_of_least {n : Nat} (p : Problem n) (steps : Nat)
    (fixed : closed p steps = true) (edge : Fin n × Fin n) (member : edge ∈ p.links) :
    Subtype (least p steps edge.1) (least p steps edge.2) := by
  apply (join_lub _ _).mpr
  intro ty used
  obtain ⟨seed,within,rfl⟩ := List.mem_map.mp used
  obtain ⟨original,arrived⟩ := List.mem_filter.mp within
  apply member_below_join
  exact List.mem_map.mpr ⟨seed,List.mem_filter.mpr
    ⟨original,reaches_after_edge p steps fixed seed.1 edge member arrived⟩,rfl⟩

/-- Every model dominates the propagated lower join, even before a
closure test passes. This is a property of the fixed all-cast order. -/
theorem below_model {n : Nat} (p : Problem n) (steps : Nat) (a : Fin n → MonoTy)
    (valid : Model p a) (j : Fin n) : Subtype (least p steps j) (a j) := by
  apply (join_lub _ _).mpr
  intro ty used
  obtain ⟨seed,within,rfl⟩ := List.mem_map.mp used
  obtain ⟨original,arrived⟩ := List.mem_filter.mp within
  exact Order.subtype_trans (valid.seed seed original)
    (reach_preserves p steps a valid.link seed.1 j arrived)

def checksWith {n : Nat} (p : Problem n) (assignment : Fin n → MonoTy) : Bool :=
  p.upper.all (fun e => SubtypeWitness.check (assignment e.1) e.2) &&
    p.demands.all (fun e => GroundCheck.accepts (assignment e.1) e.2)

def checks {n : Nat} (p : Problem n) (steps : Nat) : Bool :=
  checksWith p (least p steps)

/-- Compute each written seed row once for all checking sites. -/
def sparseRows {n : Nat} {A : Type} (p : Problem n) (seeds : List (Fin n × A)) :
    List (List (Fin n) × A) :=
  seeds.map (fun e => (sparseRow p e.1,e.2))

def valuesAt {n : Nat} {A : Type} (cached : List (List (Fin n) × A)) (j : Fin n) : List A :=
  (cached.filter (fun e => slotContains e.1 j)).map Prod.snd

theorem valuesAt_eq {n : Nat} {A : Type} (p : Problem n)
    (seeds : List (Fin n × A)) (j : Fin n) :
    valuesAt (sparseRows p seeds) j = (seeds.filter (fun e => reached p n e.1 j)).map Prod.snd := by
  have route (i : Fin n) : slotContains (sparseRow p i) j = reached p n i j :=
    sparseReached_eq p i j
  simp [valuesAt,sparseRows,List.filter_map,List.map_map,Function.comp_def,route]

def sparseLeast {n : Nat} (p : Problem n) : Fin n → MonoTy :=
  let cached := sparseRows p p.lower
  fun j => join (valuesAt cached j)

theorem sparseLeast_eq {n : Nat} (p : Problem n) (j : Fin n) :
    sparseLeast p j = least p n j := by
  simp [sparseLeast,least,seedTypes,valuesAt_eq]

def upperDecidable {n : Nat} (p : Problem n) : Bool :=
  p.upper.all (fun e => RecordDecision.supported e.2)

/-- The result is a verdict only when the generated graph closure
and the domain of the exact upper-bound checker are verified. -/
def decide {n : Nat} (p : Problem n) (steps : Nat) : Option Bool :=
  if closed p steps && upperDecidable p then some (checks p steps) else none

theorem accepted_model {n : Nat} (p : Problem n) (steps : Nat)
    (ready : closed p steps = true) (passed : checks p steps = true) :
    Model p (least p steps) := by
  obtain ⟨upper,demand⟩ := Bool.and_eq_true_iff.mp passed
  refine ⟨links_of_least p steps ready,seeds_of_least p steps,?_,?_⟩
  · intro e written
    exact SubtypeWitness.check_sound _ _ (List.all_eq_true.mp upper e written)
  · intro e written
    exact (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp demand e written)

theorem complete_checks {n : Nat} (p : Problem n) (steps : Nat)
    (supported : upperDecidable p = true) (a : Fin n → MonoTy) (existsModel : Model p a) :
    checks p steps = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro edge written
    exact (SubtypeWitness.check_exact_on_fragment _ _
      (List.all_eq_true.mp supported edge written)).mpr
        (Order.subtype_trans (below_model p steps a existsModel edge.1) (existsModel.ceiling edge written))
  · apply List.all_eq_true.mpr
    intro edge written
    exact (GroundCheck.accepts_iff _ _).mpr
      (below_model p steps a existsModel edge.1 CastTable.empty edge.2 (existsModel.need edge written))

theorem exact_when_ready {n : Nat} (p : Problem n) (steps : Nat)
    (ready : closed p steps = true) (supported : upperDecidable p = true) :
    decide p steps = some true ↔ ∃ a, Model p a := by
  simp only [decide,ready,supported,Bool.and_self,ite_true,Option.some.injEq]
  exact ⟨fun success => ⟨_,accepted_model p steps ready success⟩,fun ⟨a,model⟩ =>
    complete_checks p steps supported a model⟩

theorem rejection_is_semantic {n : Nat} (p : Problem n) (steps : Nat)
    (rejects : decide p steps = some false) : ¬ ∃ a, Model p a := by
  unfold decide at rejects
  split at rejects
  · rename_i canDecide
    have supported := (Bool.and_eq_true_iff.mp canDecide).2
    rintro ⟨a,m⟩
    have trusted := complete_checks p steps supported a m
    simp [trusted] at rejects
  · contradiction

theorem exact_at_slots {n : Nat} (p : Problem n) (supported : upperDecidable p = true) :
    decide p n = some true ↔ ∃ a, Model p a :=
  exact_when_ready p n (closes_at_slots p) supported

/-- Production starts only at written lower seeds and scans written
edges. The dense solver remains an independent specification. -/
def finish {n : Nat} (p : Problem n) : Option Bool :=
  if upperDecidable p then
    let cached := sparseRows p p.lower
    some (checksWith p (fun j => join (valuesAt cached j)))
  else none

theorem finish_eq {n : Nat} (p : Problem n) : finish p = decide p n := by
  have same : sparseLeast p = least p n := funext (sparseLeast_eq p)
  change (if upperDecidable p then some (checksWith p (sparseLeast p)) else none) = _
  simp [decide,closes_at_slots p,checks,same]

theorem join_size (types : List MonoTy) :
    GroundCheck.nodeCount (join types) =
      1 + (types.map (fun t => 1 + GroundCheck.nodeCount t)).sum := by
  induction types with
  | nil => rfl
  | cons t rest ih =>
    simp only [join,GroundCheck.nodeCount,List.map_cons,List.sum_cons,ih]
    omega

private theorem filter_sum_le {α : Type} (xs : List α) (keep : α → Bool) (cost : α → Nat) :
    ((xs.filter keep).map cost).sum ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases good : keep x <;> simp [good] <;> omega

theorem per_slot_size {n : Nat} (p : Problem n) (steps : Nat) (j : Fin n) :
    GroundCheck.nodeCount (least p steps j) ≤
      1 + (p.lower.map (fun e => 1 + GroundCheck.nodeCount e.2)).sum := by
  unfold least seedTypes
  rw [join_size,List.map_map]
  exact Nat.add_le_add_left (filter_sum_le p.lower
    (fun e => reached p steps e.1 j) (fun e => 1 + GroundCheck.nodeCount e.2)) 1

theorem finite_witness_size {n : Nat} (p : Problem n) (supported : upperDecidable p = true)
    (hasModel : ∃ a, Model p a) :
    ∃ a, Model p a ∧ ∀ j,
      GroundCheck.nodeCount (a j) ≤ 1 + (p.lower.map (fun e => 1 + GroundCheck.nodeCount e.2)).sum := by
  obtain ⟨old,has⟩ := hasModel
  exact ⟨least p n,accepted_model p n (closes_at_slots p)
      (complete_checks p n supported old has),per_slot_size p n⟩

#print axioms below_model
#print axioms closes_at_slots
#print axioms ExplicitClosure.run
#print axioms ExplicitClosure.eq_counted
#print axioms ExplicitClosure.closed
#print axioms sparse_row_exact_list
#print axioms sparseClose
#print axioms sparseClose_size
#print axioms sparseReached_eq
#print axioms finish
#print axioms finish_eq
#print axioms finite_witness_size
#print axioms exact_when_ready
#print axioms rejection_is_semantic

end Yulang.Goal.FiniteLowerGraph
