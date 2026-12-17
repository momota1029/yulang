import Yulang.SchemeRow

/-!
A call through alternative receivers is split into parallel consumers.
The old inputs move to a fresh shared row. In reverse search order each
new path goes from the former call site through a branch to the shared
row, then to an old input. The receiver list is supplied by the caller.
No assumptions on later activation or resumption are used here.
-/
namespace Yulang.ConsumerFork

open SchemeRow (Path)

abbrev Mask := Option (List Nat)
abbrev Call := Option (Nat × Mask)
abbrev Branch := List Nat × Call
abbrev Graph := Nat → List Nat
abbrev Relation := Nat → Nat → Prop

/-- The old row count is the ID assigned to shared. Sample only the changed
site, the new shared row and each branch in the new site's incoming order.
The branch calls copy the original mask in receiver order. -/
def check (site shared : Nat) (before origins : List Nat) (mask : Mask)
    (after : List Nat) (siteCall : Call) (moved : List Nat) (branches : List Branch) : Bool :=
  decide (site < shared) && before.all (fun i => decide (i < shared)) &&
  decide (2 ≤ origins.length) &&
  after == List.range' (shared + 1) origins.length &&
  siteCall == none && moved == before &&
  branches == origins.map (fun r => ([shared], some (r, mask)))

variable {site shared i j k : Nat} {before origins after moved : List Nat}
    {mask : Mask} {siteCall : Call} {branches : List Branch}

theorem exact_of_check (h : check site shared before origins mask after siteCall moved branches = true) :
    site < shared ∧ (∀ i ∈ before, i < shared) ∧ 2 ≤ origins.length ∧
    after = List.range' (shared + 1) origins.length ∧ siteCall = none ∧ moved = before ∧
    branches = origins.map (fun r => ([shared], some (r, mask))) := by
  simpa only [check, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] using h

theorem branch_of_check (h : check site shared before origins mask after siteCall moved branches = true)
    (r : Nat) (entry : origins[i]? = some r) :
    after[i]? = some (shared + 1 + i) ∧ branches[i]? = some ([shared], some (r, mask)) := by
  obtain ⟨_, _, _, rfl, _, _, rfl⟩ := exact_of_check h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp entry
  simp only [List.getElem?_range' lt, Nat.one_mul, List.getElem?_map, entry, Option.map_some, true_and]

/-- Keep just the graph facts used by reachability. The local sample cannot
establish that unrelated rows were unchanged or that all old IDs were valid. -/
structure Fork (old new : Graph) (site shared : Nat) : Prop where
  original : site < shared
  closed : ∀ j < shared, ∀ i ∈ old j, i < shared
  unchanged : ∀ j < shared, j ≠ site → new j = old j
  moved : new shared = old site
  branch : ∀ b ∈ new site, shared < b ∧ new b = [shared]

variable {old new : Graph} {calls : Nat → Call}

theorem fork_of_check
    (h : check site shared (old site) origins mask (new site) (calls site) (new shared)
      ((new site).map fun b => (new b, calls b)) = true)
    (closed : ∀ j < shared, j ≠ site → ∀ i ∈ old j, i < shared)
    (unchanged : ∀ j < shared, j ≠ site → new j = old j) :
    Fork old new site shared := by
  obtain ⟨lt, valid, _, ids, _, moved, rows⟩ := exact_of_check h
  refine ⟨lt, ?_, unchanged, moved, ?_⟩
  · intro j oldJ
    by_cases eq : j = site
    · exact eq.symm ▸ valid
    · exact closed j oldJ eq
  · intro b mem
    have bound := (List.mem_range'_1.mp (ids ▸ mem)).1
    have seen := List.mem_map_of_mem (f := fun b => (new b, calls b)) mem
    rw [rows] at seen
    obtain ⟨_, _, eq⟩ := List.mem_map.mp seen
    exact ⟨bound, (congrArg Prod.fst eq).symm⟩

/-- Edges are written in forward order. In a predecessor walk the test
belongs to the row being left. Old rows other than site use their own test. -/
def Original (old : Graph) (site : Nat) (ids : List Nat) (pass : Nat → Prop) : Relation :=
  fun i j => i ∈ old j ∧ (if j = site then ∃ b ∈ ids, pass b else pass j)

/-- Site and shared now copy. Each branch is tested independently by ID. -/
def Split (new : Graph) (site shared : Nat) (pass : Nat → Prop) : Relation :=
  fun i j => i ∈ new j ∧ (j = site ∨ j = shared ∨ pass j)

/-- Track positive lengths separately so a self-edge cannot be justified
just by the reflexive path. -/
def Positive (edge : Relation) (i k : Nat) : Prop :=
  ∃ j, edge i j ∧ Path edge j k

def Preserves (n : Nat) (left right : Relation) : Prop :=
  ∀ i < n, ∀ j < n, Positive left i j ↔ Positive right i j

variable {pass : Nat → Prop} {left right last : Relation} {m n : Nat}

private theorem path_iff_positive : Path left i j ↔ i = j ∨ Positive left i j := by
  constructor
  · intro p
    cases p with
    | refl => exact .inl rfl
    | step e tail => exact .inr ⟨_, e, tail⟩
  · rintro (rfl | ⟨_, e, tail⟩)
    · exact .refl _
    · exact .step e tail

theorem Preserves.path_iff (h : Preserves n left right) (hi : i < n) (hj : j < n) :
    Path left i j ↔ Path right i j := by
  rw [path_iff_positive, path_iff_positive, h i hi j hj]

/-- Repeated rewrites may introduce more rows. The previous row bound
continues to hold for the endpoints of the composed statement. -/
theorem Preserves.trans (h : Preserves n left right) (next : Preserves m right last)
    (grows : n ≤ m) : Preserves n left last :=
  fun i hi j hj => (h i hi j hj).trans (next i (Nat.lt_of_lt_of_le hi grows)
    j (Nat.lt_of_lt_of_le hj grows))

private theorem expand_step (fork : Fork old new site shared)
    (edge : Original old site (new site) pass i j) (hj : j < shared)
    (tail : Path (Split new site shared pass) j k) :
    i < shared ∧ Positive (Split new site shared pass) i k := by
  refine ⟨fork.closed j hj i edge.1, ?_⟩
  obtain ⟨link, allowed⟩ := edge
  split at allowed
  · next eq =>
    subst j
    obtain ⟨b, branch, ok⟩ := allowed
    have enter : Split new site shared pass b site := ⟨branch, .inl rfl⟩
    have take : Split new site shared pass shared b :=
      ⟨by rw [(fork.branch b branch).2]; exact .head _, .inr (.inr ok)⟩
    refine ⟨shared, ⟨?_, .inr (.inl rfl)⟩, .step take (.step enter tail)⟩
    rw [fork.moved]
    exact link
  · next ne =>
    exact ⟨j, ⟨by rw [fork.unchanged j hj ne]; exact link, .inr (.inr allowed)⟩, tail⟩

private theorem expand (fork : Fork old new site shared)
    (p : Path (Original old site (new site) pass) i k) (hk : k < shared) :
    i < shared ∧ Path (Split new site shared pass) i k := by
  induction p with
  | refl => exact ⟨hk, .refl _⟩
  | step e _ ih =>
    obtain ⟨bound, path⟩ := ih hk
    obtain ⟨lt, positive⟩ := expand_step fork e bound path
    exact ⟨lt, path_iff_positive.mpr (.inr positive)⟩

/-- When the reverse walk is between site and an old predecessor, retain
the old suffix up to site. At shared we have already crossed a passing
branch. At the branch itself no success has yet been assumed. -/
private def Pending (old new : Graph) (site shared : Nat)
    (pass : Nat → Prop) (i k : Nat) : Prop :=
  Path (Original old site (new site) pass) site k ∧
    (i ∈ new site ∨ (i = shared ∧ ∃ b ∈ new site, pass b))

private theorem compress_step (fork : Fork old new site shared)
    (edge : Split new site shared pass i j)
    (tail : (j < shared ∧ Path (Original old site (new site) pass) j k) ∨
      Pending old new site shared pass j k) :
    (i < shared ∧ Positive (Original old site (new site) pass) i k) ∨
      Pending old new site shared pass i k := by
  obtain ⟨link, allowed⟩ := edge
  rcases tail with ⟨hj, path⟩ | ⟨path, branch | ⟨eq, somePass⟩⟩
  · by_cases eq : j = site
    · subst j
      exact .inr ⟨path, .inl link⟩
    · rw [fork.unchanged j hj eq] at link
      refine .inl ⟨fork.closed j hj i link, j, ⟨link, ?_⟩, path⟩
      rw [ite_eq_right eq]
      exact (allowed.resolve_left eq).resolve_left (Nat.ne_of_lt hj)
  · obtain ⟨lt, row⟩ := fork.branch j branch
    rw [row] at link
    have ne := Nat.ne_of_gt (Nat.lt_trans fork.original lt)
    have ok := (allowed.resolve_left ne).resolve_left (Nat.ne_of_gt lt)
    exact .inr ⟨path, .inr ⟨List.mem_singleton.mp link, j, branch, ok⟩⟩
  · subst j
    rw [fork.moved] at link
    exact .inl ⟨fork.closed site fork.original i link, site, ⟨link, by simpa using somePass⟩, path⟩

private theorem compress (fork : Fork old new site shared)
    (p : Path (Split new site shared pass) i k) (hk : k < shared) :
    (i < shared ∧ Path (Original old site (new site) pass) i k) ∨
      Pending old new site shared pass i k := by
  induction p with
  | refl => exact .inl ⟨hk, .refl _⟩
  | step e _ ih =>
    rcases compress_step fork e (ih hk) with ⟨lt, positive⟩ | pending
    · exact .inl ⟨lt, path_iff_positive.mpr (.inr positive)⟩
    · exact .inr pending

/-- All old endpoint pairs, including equal endpoints. Paths may pass
through the fork any number of times and use any passing branch each time. -/
theorem Fork.preserves (fork : Fork old new site shared) (pass : Nat → Prop) :
    Preserves shared (Original old site (new site) pass) (Split new site shared pass) := by
  intro i hi k hk
  constructor
  · rintro ⟨j, edge, tail⟩
    obtain ⟨bound, path⟩ := expand fork tail hk
    exact (expand_step fork edge bound path).2
  · rintro ⟨j, edge, tail⟩
    rcases compress_step fork edge (compress fork tail hk) with ⟨_, positive⟩ | ⟨_, pending⟩
    · exact positive
    · rcases pending with branch | ⟨eq, _⟩
      · exact (Nat.lt_asymm hi (fork.branch i branch).1).elim
      · exact (Nat.ne_of_lt hi eq).elim

theorem path_iff_of_check
    (h : check site shared (old site) origins mask (new site) (calls site) (new shared)
      ((new site).map fun b => (new b, calls b)) = true)
    (closed : ∀ j < shared, j ≠ site → ∀ i ∈ old j, i < shared)
    (unchanged : ∀ j < shared, j ≠ site → new j = old j)
    (pass : Nat → Prop) (hi : i < shared) (hj : j < shared) :
    Path (Original old site (new site) pass) i j ↔ Path (Split new site shared pass) i j :=
  ((fork_of_check h closed unchanged).preserves pass).path_iff hi hj

end Yulang.ConsumerFork
