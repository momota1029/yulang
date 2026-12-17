import Yulang.SccAlgorithm
import Yulang.SccBitset

/-! Normalizing a component's retained exits. Only use word scans for
dense rows. If a sparse row still needs sorting, scatter once. Already
ordered rows can bypass both paths. The result is independent even of
whether earlier rows were normalized before seeing a sparse row. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep.Hybrid

variable {g : Graph} {n i : Nat} {xs : List Nat}

def increasing : List Nat → Bool
  | a :: b :: tail => decide (a < b) && increasing (b :: tail)
  | _ => true

theorem increasing_iff : increasing xs = true ↔ xs.Pairwise (· < ·) := by
  induction xs using increasing.induct with
  | case1 a b tail ih =>
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons (a := a)]
    constructor
    · rintro ⟨less, ordered⟩
      refine ⟨fun x mem => ?_, ordered⟩
      rcases List.mem_cons.mp mem with rfl | right
      · exact less
      · exact Nat.lt_trans less ((List.pairwise_cons.mp ordered).1 x right)
    · exact fun ⟨lt, rest⟩ => ⟨lt b List.mem_cons_self, rest⟩
  | case2 ys h =>
    cases ys with
    | nil => simp [increasing]
    | cons a xs =>
      cases xs with
      | nil => simp [increasing]
      | cons b more => exact (h a b more rfl).elim

/-- The Boolean is a certificate that the row needs no further work.
False also permits bypassing row preparation after a deferred row. -/
def prepare (n : Nat) (enabled : Bool) (xs : List Nat) : Bool × List Nat :=
  if enabled && increasing xs then (true, xs)
  else if enabled && decide (Bitset.words n ≤ xs.length) then (true, Bitset.row n xs)
  else (false, xs)

theorem prepared (valid : ∀ j ∈ xs, j < n) (enabled : Bool) :
    let p := prepare n enabled xs
    (∀ j, j ∈ p.2 ↔ j ∈ xs) ∧ (p.1 → p.2.Pairwise (· < ·)) ∧ p.2.length ≤ xs.length := by
  unfold prepare
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact ⟨fun _ => Iff.rfl, fun _ => increasing_iff.mp h.2, Nat.le_refl _⟩
  split
  · exact ⟨Bitset.mem_row valid, fun _ => Bitset.ordered .., Bitset.length_le ..⟩
  · exact ⟨fun _ => Iff.rfl, by simp, Nat.le_refl _⟩

def stage (g : Graph) (enabled : Nat → Bool) :=
  g.mapIdx fun i xs => prepare g.size (enabled i) xs

def output (g : Graph) (enabled : Nat → Bool) :=
  let m := stage g enabled
  if m.all Prod.fst then m.map Prod.snd else normalize (m.map Prod.snd)

theorem exact (valid : Bounded g) (enabled : Nat → Bool) :
    output g enabled = normalize g := by
  let m := stage g enabled
  have len : (m.map Prod.snd).size = g.size := by simp [m, stage]
  have eq (i : Nat) (hi : i < g.size) :
      m[i]'(by simpa [m, stage] using hi) = prepare g.size (enabled i) g[i] := by
    simp [m, stage]
  have proof (i : Nat) (hi : i < m.size) :
      (∀ j, j ∈ m[i].2 ↔ j ∈ next g i) ∧ (m[i].1 → m[i].2.Pairwise (· < ·)) := by
    have hin : i < g.size := by simpa [m, stage] using hi
    rw [eq i hin, show next g i = g[i] by simp [next, hin]]
    obtain ⟨mem, order, _⟩ := prepared (n := g.size) (xs := g[i])
      (fun _ h => valid (i := i) (by simpa [next, hin] using h)) (enabled i)
    exact ⟨mem, order⟩
  have mem (i j : Nat) : j ∈ next (m.map Prod.snd) i ↔ j ∈ next g i := by
    by_cases hi : i < m.size
    · simpa [next, hi] using (proof i hi).1 j
    · have hin : ¬i < g.size := by simpa [m, stage] using hi
      simp [next, hi, hin]
  have bounded : Bounded (m.map Prod.snd) := by
    intro i j h
    rw [len]
    exact valid ((mem i j).mp h)
  change (if m.all Prod.fst then m.map Prod.snd else normalize (m.map Prod.snd)) = _
  split
  · rename_i ready
    apply Array.ext (len.trans (normalize_size g).symm)
    intro i hi ho
    have hm : i < m.size := by simpa using hi
    have sorted := (proof i hm).2 (Array.all_eq_true.mp ready _ hm)
    rw [Array.getElem_map, canonical valid sorted (proof i hm).1]
    rw [next, Array.getElem?_eq_getElem ho]; rfl
  · apply Array.ext (by simp only [normalize_size, len])
    intro i hi ho
    have same (j : Nat) := (normalize_mem (i := i) (j := j) bounded).trans (mem i j)
    have h := canonical valid (normalize_sorted (m.map Prod.snd) i) same
    simpa only [next, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem ho, Option.getD_some] using h

/-- Count a comparison per adjacent pair at most, plus all potential
word operations. Deferred rows are already covered by normalizationScans. -/
def extra (n : Nat) (xs : List Nat) :=
  xs.length + if Bitset.words n ≤ xs.length then Bitset.scans n xs else 0

theorem extra_bound (n : Nat) (xs : List Nat) : extra n xs ≤ 5 * xs.length := by
  unfold extra
  split
  · rename_i dense
    have := Bitset.scan_bound dense
    omega
  · omega

theorem graph_extra (g : Graph) :
    (g.toList.map (extra g.size)).sum ≤ 5 * Local.arcCount g := by
  unfold Local.arcCount
  generalize g.toList = rows
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := extra_bound g.size x
    omega

end Yulang.UnifiedInference.SccProjection.Sweep.Hybrid

namespace Yulang.UnifiedInference.SccProjection

variable {g : Graph} {ss : List Nat}

/-- Which rows see a deferred sparse row depends on component order.
Every such execution gives the same arrays as the all-bucket algorithm. -/
def hybrid (g : Graph) (ss : List Nat) (enabled : Nat → Bool) :=
  let parts := Kosaraju.partition g
  let t := (parts.foldl (Sweep.Rust.run g (Sweep.mask g ss))
    (Sweep.initial g.size)).trace g ss
  {t with after := Sweep.Hybrid.output t.after enabled}

theorem hybrid_eq (valid : Bounded g) (ss : List Nat) (enabled : Nat → Bool) :
    hybrid g ss enabled = algorithm g ss := by
  have order := Kosaraju.schedule valid
  obtain ⟨_, h, _⟩ := Sweep.Correct.process valid order (Sweep.start g ss)
  have bounded : Bounded (Sweep.reduce g ss (Kosaraju.partition g)).after := by
    intro i j mem
    change j < ((Kosaraju.partition g).foldl (Sweep.step g (Sweep.mask g ss))
      (Sweep.initial g.size)).out.size
    rw [h.out]
    exact h.bounded j (h.stored i j mem).2.2
  have same : Sweep.Rust.run g (Sweep.mask g ss) = Sweep.step g (Sweep.mask g ss) := by
    funext s a
    simp only [Sweep.Rust.run, Sweep.Rust.select_eq, Sweep.step]
  unfold hybrid algorithm
  rw [same, Sweep.Rust.project_eq]
  change {Sweep.reduce g ss (Kosaraju.partition g) with
    after := Sweep.Hybrid.output (Sweep.reduce g ss (Kosaraju.partition g)).after enabled} = _
  rw [Sweep.Hybrid.exact bounded]
  rfl

theorem hybrid_bound (valid : Bounded g) (ss : List Nat) :
    graphScans g ss + ((Sweep.reduce g ss (Kosaraju.partition g)).after.toList.map
        (Sweep.Hybrid.extra g.size)).sum ≤
      14 * g.size + ss.length + 11 * Local.arcCount g := by
  have order := Kosaraju.schedule valid
  have extra := Sweep.Hybrid.graph_extra (Sweep.reduce g ss (Kosaraju.partition g)).after
  obtain ⟨_, h, _⟩ := Sweep.Correct.process valid order (Sweep.start g ss)
  rw [show (Sweep.reduce g ss (Kosaraju.partition g)).after.size = g.size from h.out] at extra
  have := Sweep.edges_le valid order ss
  have := graph_bound valid ss
  omega

end Yulang.UnifiedInference.SccProjection
