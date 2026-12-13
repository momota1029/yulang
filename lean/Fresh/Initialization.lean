import Yulang.EvaluationOrder

/-! §2. A function mentioned during initialization must be safe at
    the earliest such site. Later sites can reuse the entire visited
    set, including through mutually recursive calls. -/
namespace Fresh.Initialization
open Yulang.FiniteReachability
attribute [local instance] Yulang.FiniteReachability.finMem

structure Site (n : Nat) where
  time : Nat
  roots : List (Fin n)

variable {n : Nat} (adj : Adj n) (need : Fin n → Nat)

/-- The threshold is zero for a pure value, and one past the binding
    position for a computation. Only check newly reached vertices. -/
def visit (t : Nat) : Nat → List (Fin n) → List (Fin n) → Scan n × Bool
  | 0,seen,_ | _+1,seen,[] => (⟨seen,0⟩,true)
  | k+1,seen,i::qs =>
    if i ∈ seen then
      let r := visit t k seen qs
      (r.1.bump,r.2)
    else
      let r := visit t k (i::seen) (adj i ++ qs)
      (r.1.bump,decide (need i ≤ t) && r.2)

theorem project (t k seen todo) :
    (visit adj need t k seen todo).1 = scan adj k seen todo := by
  induction k generalizing seen todo with
  | zero => rfl
  | succ k ih =>
    cases todo with
    | nil => rfl
    | cons i qs => by_cases h : i ∈ seen <;> simp [visit,scan,h,ih]

def reserve (seen : List (Fin n)) := credits adj seen (List.finRange n)

theorem remaining (k seen todo) :
    let r := scan adj k seen todo
    r.pops + reserve adj r.seen ≤ todo.length + reserve adj seen := by
  induction k generalizing seen todo with
  | zero => simp [scan]
  | succ k ih =>
    cases todo with
    | nil => simp [scan]
    | cons i qs =>
      rw [scan]
      split
      · have := ih seen qs
        simp only [Scan.bump,List.length_cons] at *
        omega
      next h =>
        have pay := debit adj seen i h (List.finRange n)
        have rest := ih (i::seen) (adj i ++ qs)
        simp only [List.mem_finRange,↓reduceIte,reserve,Scan.bump,List.length_append,
          List.length_cons] at *
        omega

def Ready (t : Nat) (vs : List (Fin n)) := ∀ i ∈ vs, need i ≤ t

theorem ready (t k seen todo) :
    Ready need t (scan adj k seen todo).seen ↔
      Ready need t seen ∧ (visit adj need t k seen todo).2 = true := by
  induction k generalizing seen todo with
  | zero => simp [scan,visit]
  | succ k ih =>
    cases todo with
    | nil => simp [scan,visit]
    | cons i qs =>
      rw [scan,visit]
      by_cases h : i ∈ seen <;> simp only [h,↓reduceIte,Scan.bump,ih]
      simp [Ready,and_assoc,and_left_comm]

theorem containment (k seen todo) (allowed : Fin n → Prop)
    (ok : ∀ i ∈ seen, allowed i) (roots : ∀ i ∈ todo, allowed i)
    (closed : ∀ i, allowed i → ∀ j ∈ adj i, allowed j) :
    ∀ i ∈ (scan adj k seen todo).seen, allowed i := by
  induction k generalizing seen todo with
  | zero => exact ok
  | succ k ih =>
    cases todo with
    | nil => exact ok
    | cons i qs =>
      obtain ⟨here,rest⟩ := List.forall_mem_cons.mp roots
      rw [scan]
      split
      · exact ih _ _ ok rest
      exact ih _ _ (List.forall_mem_cons.mpr ⟨here,ok⟩)
        (List.forall_mem_append.mpr ⟨closed _ here,rest⟩)

def Closed (seen : List (Fin n)) := ∀ i ∈ seen, ∀ j ∈ adj i, j ∈ seen

def Valid (s : Site n) := ∀ i, Reach adj s.roots i → need i ≤ s.time

theorem at_site (s : Site n) (seen k)
    (budgeted : budget adj seen s.roots ≤ k)
    (past : Ready need s.time seen) (done : Closed adj seen) :
    let r := visit adj need s.time k seen s.roots
    Closed adj r.1.seen ∧ (r.2 = true ↔ Valid adj need s) := by
  obtain ⟨_,start,closed⟩ := finish adj k seen s.roots budgeted
    (fun i v j e => .inl (done i v j e))
  dsimp only
  rw [project]
  refine ⟨closed,?_⟩
  rw [← (and_iff_right past : (Ready need s.time seen ∧ (visit adj need s.time k seen s.roots).2 = true) ↔ _),← ready]
  constructor
  · intro h i path
    apply h
    induction path with
    | seed m => exact start m
    | step _ e ih => exact closed _ ih _ e
  · intro ok i m
    have sub := containment adj k seen s.roots (fun j => j ∈ seen ∨ Reach adj s.roots j)
      (fun _ h => .inl h) (fun _ h => .inr (.seed h))
      (fun a h b e => h.imp (fun v => done a v b e) (fun v => .step v e))
    exact (sub i m).elim (past i) (ok i)

def roots (ss : List (Site n)) := (ss.map fun s => s.roots.length).sum

def sweep : List (Site n) → Nat → List (Fin n) → Bool × Nat
  | [],_,_ => (true,0)
  | s::ss,k,seen =>
    let r := visit adj need s.time k seen s.roots
    let tail := sweep ss (k - r.1.pops) r.1.seen
    (r.2 && tail.1,r.1.pops + tail.2)

def check (ss : List (Site n)) := sweep adj need ss (roots ss + reserve adj []) []

theorem sweep_bound (ss k seen) :
    (sweep adj need ss k seen).2 ≤ roots ss + reserve adj seen := by
  induction ss generalizing k seen with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    let r := scan adj k seen s.roots
    have pay : r.pops + reserve adj r.seen ≤ s.roots.length + reserve adj seen :=
      remaining ..
    have h := ih (k - r.pops) r.seen
    simp only [sweep,project,roots,List.map_cons,List.sum_cons] at h ⊢
    unfold r at h pay
    omega

/-- Count the pops for the whole file, even for rejected programs.
    There is no multiplication by the number of initializers. -/
theorem cost (ss) :
    (check adj need ss).2 ≤ roots ss + ((List.finRange n).map fun i => (adj i).length).sum := by
  simpa [check,reserve,credits] using
    sweep_bound adj need ss (roots ss + reserve adj []) []

def Sorted (ss : List (Site n)) := ss.Pairwise (fun a b => a.time ≤ b.time)

theorem sweep_exact (ss k seen) (sorted : Sorted ss)
    (enough : roots ss + reserve adj seen ≤ k) (done : Closed adj seen)
    (past : ∀ s ∈ ss, Ready need s.time seen) :
    (sweep adj need ss k seen).1 = true ↔ ∀ s ∈ ss, Valid adj need s := by
  induction ss generalizing k seen with
  | nil => simp [sweep]
  | cons s ss ih =>
    obtain ⟨ordered,sorted⟩ := List.pairwise_cons.mp sorted
    simp only [roots,List.map_cons,List.sum_cons] at enough
    have budgeted : budget adj seen s.roots ≤ k := by unfold budget; unfold reserve at enough; omega
    have old := past s (.head _)
    obtain ⟨closed,iff⟩ := at_site adj need s seen k budgeted old done
    simp only [sweep,Bool.and_eq_true,List.forall_mem_cons,iff]
    apply and_congr_right
    intro ok
    apply ih _ _ sorted _ closed
    · have all := (ready adj need s.time k seen s.roots).mpr ⟨old,iff.mpr ok⟩
      rw [project]
      exact fun q m i h => Nat.le_trans (all i h) (ordered q m)
    · rw [project]
      have bound := remaining adj k seen s.roots
      unfold roots
      omega

theorem exact_check (ss) (sorted : Sorted ss) :
    (check adj need ss).1 = true ↔ ∀ s ∈ ss, Valid adj need s :=
  sweep_exact adj need ss _ [] sorted (Nat.le_refl _) (by simp [Closed]) (by simp [Ready])

open Yulang.EvaluationOrder

def threshold (p : Program n) (i : Fin n) :=
  if p.computed i then p.position i + 1 else 0

def site (s : Statement n) : Site n := ⟨s.position,s.expression.references 0⟩

theorem ordered_at (p : Program n) (s : Statement n) :
    Valid p.graph (threshold p) (site s) ↔ OrderedAt p s.position s.expression := by
  simp only [Valid,OrderedAt,site,depends_iff_reach]
  apply forall_congr'
  intro i
  cases h : p.computed i <;> simp [threshold,h,Nat.succ_le_iff]

def initializers (p : Program n) : List (Statement n) :=
  ((List.finRange n).filter p.computed).map fun i => ⟨p.position i,p.body i⟩

/-- Positions in the existing dependency calculus need not be in
    array order. Sort obligations only, without reordering evaluation. -/
def schedule (p : Program n) (ss : List (Statement n)) :=
  ((initializers p ++ ss).map site).mergeSort (fun a b => decide (a.time ≤ b.time))

theorem sorted_schedule (p : Program n) (ss) : Sorted (schedule p ss) := by
  have h := List.pairwise_mergeSort (le := fun a b : Site n => decide (a.time ≤ b.time))
    (trans := by
      intro a b c ab bc
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (total := by
      intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total _ _) ((initializers p ++ ss).map site)
  simpa only [Sorted,schedule,decide_eq_true_eq] using h

def ordered (p : Program n) (ss : List (Statement n)) :=
  check p.graph (threshold p) (schedule p ss)

theorem ordered_iff (p : Program n) (ss) :
    (ordered p ss).1 = true ↔ Ordered p ss := by
  rw [ordered,exact_check _ _ _ (sorted_schedule ..)]
  simp only [schedule,List.mem_mergeSort,List.forall_mem_map,List.forall_mem_append,ordered_at,
    initializers,List.mem_filter,List.mem_finRange,true_and,Ordered]

theorem agrees (p : Program n) (ss) :
    (ordered p ss).1 = Yulang.EvaluationOrder.check p ss := by
  apply Bool.eq_iff_iff.mpr
  rw [ordered_iff,Yulang.EvaluationOrder.check_exact]

end Fresh.Initialization
