import Yulang.UpperWork

/-!
# The unfuelled loop and its cost

Weight each queued vertex by one to count pops, or by its out-degree
to count visits to adjacency entries. Saving one rank unit pays the
entire weight of a push, even when the destination is already pending.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper

open Region (Lower)

variable {k i j : Nat} {g : Graph} {s r : State} {u : Cap} {seed : Nat → Cap}
  {table : Array Cap} {xs : List Nat}

def Small (k : Nat) (u : Cap) := ∀ x, u = some x → score x ≤ k

def rank (k : Nat) : Cap → Nat
  | none => k+1
  | some x => score x

private theorem drops {a b : Cap} (small : Small k b) (ne : meet a b ≠ a) :
    rank k (meet a b) < rank k a ∧ Small k (meet a b) := by
  cases a <;> cases b <;> simp [meet,Option.or] at ne
  · rename_i x
    exact ⟨Nat.lt_succ_of_le (small _ rfl),small⟩
  · rename_i x y
    have h := loss x y ne
    refine ⟨h,?_⟩
    intro z e
    cases e
    rw [show meetLower x y = meetLower y x from by
      simp [meetLower,BitVec.and_comm,Bool.and_comm]]
    by_cases eq : meetLower y x = y
    · rw [eq]; exact small _ rfl
    exact Nat.le_trans (Nat.le_of_lt (loss y x eq)) (small _ rfl)

def budget (k : Nat) (w : Nat → Nat) (a : Array Cap) (ids : List Nat) :=
  (ids.map fun i => rank k (a[i]?.getD none) * w i).sum

def credit (k : Nat) (w : Nat → Nat) (s : State) :=
  (s.work.map w).sum + budget k w s.table (List.range s.table.size)

def Cheap (k : Nat) (s : State) := ∀ i, Small k (s.read i)

private theorem saved (hi : i < table.size)
    (gain : rank k u < rank k (table[i]?.getD none)) (w : Nat → Nat) (ids : List Nat) :
    budget k w (table.setIfInBounds i u) ids + (if i ∈ ids then w i else 0) ≤
      budget k w table ids := by
  induction ids with
  | nil => simp [budget]
  | cons j ids ih =>
    have expand (a : Array Cap) :
        budget k w a (j::ids) = rank k (a[j]?.getD none) * w j + budget k w a ids := by
      simp [budget]
    rw [expand,expand]
    by_cases eq : i = j
    · subst j
      have pay := Nat.mul_le_mul_right (w i) gain
      rw [Nat.succ_mul] at pay
      simp only [Array.getElem?_setIfInBounds,hi,↓reduceIte,Option.getD_some,
        ite_eq_left (List.mem_cons_self ..)]
      omega
    · simp only [Array.getElem?_setIfInBounds,eq,↓reduceIte,List.mem_cons,false_or]
      omega

private theorem paid (small : Small k u) (cheap : Cheap k s)
    (hi : i < s.table.size) (w : Nat → Nat) :
    Cheap k (send u s i) ∧ credit k w (send u s i) ≤ credit k w s := by
  unfold send; dsimp only; split
  · exact ⟨cheap,Nat.le_refl _⟩
  rename_i ne
  obtain ⟨down,cap⟩ := drops small ne
  constructor
  · intro j
    by_cases e : i = j
    · subst j; simpa only [State.read,Array.getElem?_setIfInBounds,hi,↓reduceIte,
        Option.getD_some] using cap
    simpa only [State.read,Array.getElem?_setIfInBounds,e,↓reduceIte] using cheap j
  · have h := saved hi down w (List.range s.table.size)
    rw [ite_eq_left (List.mem_range.mpr hi)] at h
    simp only [credit,Array.size_setIfInBounds,List.map_cons,List.sum_cons]
    omega

private theorem paid_scan (small : Small k u) (cheap : Cheap k s)
    (ok : ∀ j ∈ xs, j < s.table.size) (w : Nat → Nat) :
    Cheap k (scan u s xs) ∧ credit k w (scan u s xs) ≤ credit k w s := by
  induction xs generalizing s with
  | nil => exact ⟨cheap,Nat.le_refl _⟩
  | cons j js ih =>
    obtain ⟨h,p⟩ := paid small cheap (ok _ List.mem_cons_self) w
    obtain ⟨h',q⟩ := ih h (by rw [send_size]; exact fun _ e => ok _ (.tail _ e))
    exact ⟨h',Nat.le_trans q p⟩

theorem decreasing (ok : Bounded g) (h : Correct g seed ⟨table,i::xs⟩)
    (cheap : Cheap k ⟨table,i::xs⟩) (w : Nat → Nat) :
    Cheap k (pop g table i xs) ∧
      w i + credit k w (pop g table i xs) ≤ credit k w ⟨table,i::xs⟩ := by
  obtain ⟨a,b⟩ := paid_scan (s := ⟨table,xs⟩) (xs := next g i) (cheap i)
    (fun j => cheap j) (fun _ e => h.size.symm ▸ ok e) w
  refine ⟨a,?_⟩
  change w i + credit k w (scan _ _ _) ≤ _
  exact Nat.le_trans (Nat.add_le_add_left b (w i)) (by
    simp only [credit,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.le_refl])

def Low (k : Nat) (g : Graph) (seed : Nat → Cap) := ∀ i, i < g.size → Small k (seed i)

theorem start_cheap (low : Low k g seed) : Cheap k (initial g seed) := by
  intro i
  by_cases hi : i < g.size
  · rw [initial_read hi]; exact low i hi
  simp [State.read,initial,hi,Small]

theorem initial_credit (low : Low k g seed) (w : Nat → Nat) :
    credit k w (initial g seed) ≤ (k+1) * ((List.range g.size).map w).sum := by
  simp only [credit,initial,List.map_reverse,List.sum_reverse,Array.size_ofFn]
  suffices ∀ ids : List Nat, (∀ i ∈ ids, i < g.size) →
      ((ids.filter fun i => (seed i).isSome).map w).sum +
        budget k w (initial g seed).table ids ≤ (k+1) * (ids.map w).sum from
    this _ fun _ e => List.mem_range.mp e
  intro ids
  induction ids with
  | nil => simp [budget]
  | cons i ids ih =>
    intro ok
    have hi := ok _ List.mem_cons_self
    have tail := ih fun _ e => ok _ (.tail _ e)
    have expand : budget k w (initial g seed).table (i::ids) =
        rank k (seed i) * w i + budget k w (initial g seed).table ids := by
      rw [← initial_read (seed := seed) hi]; simp [budget,State.read]
    rw [expand,List.filter_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    cases e : seed i with
    | none => simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,rank]; omega
    | some x =>
      have pay := Nat.mul_le_mul_right (w i) (low i hi _ e)
      rw [Nat.succ_mul] at tail
      simp only [Option.isSome_some,↓reduceIte,List.map_cons,List.sum_cons,rank,
        Nat.succ_mul]
      omega

def execute (g : Graph) : Nat → State → State
  | 0, s => s
  | _+1, ⟨a,[]⟩ => ⟨a,[]⟩
  | fuel+1, ⟨a,i::xs⟩ => execute g fuel (pop g a i xs)

/-- The relation has no fuel. Both counts refer to actual iterations,
including repeated visits of vertices and duplicate edges. -/
inductive Run (g : Graph) : State → Nat → Nat → State → Prop where
  | done {a : Array Cap} : Run g ⟨a,[]⟩ 0 0 ⟨a,[]⟩
  | step {a : Array Cap} {i p e : Nat} {xs : List Nat} {r : State} :
      Run g (pop g a i xs) p e r → Run g ⟨a,i::xs⟩ (p+1) ((next g i).length+e) r

private theorem terminates (ok : Bounded g) (h : Correct g seed s)
    (cheap : Cheap k s) (fuel : Nat) (enough : credit k (fun _ => 1) s ≤ fuel) :
    ∃ p e, Run g s p e (execute g fuel s) := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨a,_|⟨i,xs⟩⟩
    · exact ⟨_,_,.done⟩
    simp [credit] at enough
  | succ n ih =>
    rcases s with ⟨a,_|⟨i,xs⟩⟩
    · exact ⟨_,_,.done⟩
    obtain ⟨cheap',pay⟩ := decreasing ok h cheap (fun _ => 1)
    obtain ⟨_,_,run⟩ := ih (h.advance ok) cheap' (by omega)
    exact ⟨_,_,.step run⟩

variable {p e : Nat}

theorem Run.exact (run : Run g s p e r) (ok : Bounded g) (h : Correct g seed s) :
    r.work = [] ∧ Correct g seed r ∧ ∀ n ≥ p, execute g n s = r := by
  induction run with
  | done => exact ⟨rfl,h,fun n _ => by cases n <;> rfl⟩
  | step _ ih =>
    obtain ⟨done,c,exec⟩ := ih (h.advance ok)
    refine ⟨done,c,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact exec n (by omega)

theorem Run.cost (run : Run g s p e r) (ok : Bounded g) (h : Correct g seed s)
    (cheap : Cheap k s) :
    p ≤ credit k (fun _ => 1) s ∧ e ≤ credit k (fun i => (next g i).length) s := by
  induction run with
  | done => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step _ ih =>
    obtain ⟨h',one⟩ := decreasing ok h cheap (fun _ => 1)
    have edges := (decreasing ok h cheap (fun i => (next g i).length)).2
    obtain ⟨a,b⟩ := ih (h.advance ok) h'
    constructor <;> omega

def solve (g : Graph) (seed : Nat → Cap) := execute g (12 * g.size) (initial g seed)

theorem all_low (g : Graph) (seed : Nat → Cap) : Low 11 g seed :=
  fun _ _ x _ => score_limit x

private theorem pops (low : Low k g seed) :
    credit k (fun _ => 1) (initial g seed) ≤ (k+1) * g.size := by
  have ones (ids : List Nat) : (ids.map (fun _ => 1)).sum = ids.length := by
    induction ids <;> simp_all [Nat.add_comm]
  simpa only [ones,List.length_range] using initial_credit low (fun _ => 1)

theorem linear (ok : Bounded g) (low : Low k g seed) :
    ∃ p e, Run g (initial g seed) p e (solve g seed) ∧
      p ≤ (k+1) * g.size ∧ e ≤ (k+1) * Local.arcCount g := by
  have init := start g seed
  have cheap := start_cheap (all_low g seed)
  obtain ⟨p,e,run⟩ := terminates ok init cheap _ (pops (all_low g seed))
  have cost := run.cost ok init (start_cheap low)
  refine ⟨_,_,run,Nat.le_trans cost.1 (pops low),Nat.le_trans cost.2 ?_⟩
  rw [← Local.edge_count,Components.edges,List.length_flatMap]
  simpa using initial_credit low (fun i => (next g i).length)

theorem solve_iff (ok : Bounded g) (seed : Nat → Cap) (i : Nat) (t : Option Lower.Tag) :
    Allows ((solve g seed).read i) t ↔ Required g seed i t := by
  obtain ⟨_,_,run,_⟩ := linear ok (all_low g seed)
  obtain ⟨done,h,_⟩ := run.exact ok (start _ _)
  exact h.exact done i t

end Yulang.UnifiedInference.SccProjection.Upper
