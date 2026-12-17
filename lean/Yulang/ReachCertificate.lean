/-!
Checks first-visit traces relative to supplied seeds and adjacency lists.
The graph may have cycles, duplicate edges and unreachable vertices.
-/
namespace Yulang.ReachCertificate

inductive Reaches (next : Nat → List Nat) (seeds : List Nat) : Nat → Prop where
  | seed {i : Nat} : i ∈ seeds → Reaches next seeds i
  | step {i j : Nat} : Reaches next seeds i → j ∈ next i → Reaches next seeds j

-- The supplied vertex IDs are intended to be compact. Natural-number masks
-- let kernel reduction reuse the sets computed for each suffix of the trace.
private def bits : List Nat → Nat
  | [] => 0
  | i :: rest => (1 <<< i) ||| bits rest

private theorem bits_spec (xs : List Nat) (i : Nat) : (bits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bits, Nat.zero_testBit]
  | cons j xs ih =>
    simp only [bits, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := j)]

private def targets (next : Nat → List Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => bits (next i) ||| targets next rest

private theorem targets_spec (next : Nat → List Nat) (xs : List Nat) (i : Nat) :
    (targets next xs).testBit i = true ↔ ∃ j ∈ xs, i ∈ next j := by
  induction xs with
  | nil => simp [targets, Nat.zero_testBit]
  | cons j xs ih => simp [targets, Nat.testBit_or, bits_spec, ih]

/-- Reading the trace backwards makes the earlier visits the tail at each step. -/
private def visits (next : Nat → List Nat) (seeds : List Nat) : List Nat → Bool
  | [] => true
  | i :: earlier =>
      !(bits earlier).testBit i &&
      (bits seeds ||| targets next earlier).testBit i &&
      visits next seeds earlier

/-- Also accepts a prefix when the search stopped at a witness. -/
def sound (next : Nat → List Nat) (seeds order : List Nat) : Bool :=
  visits next seeds order.reverse

private def closed (next : Nat → List Nat) (seeds order : List Nat) : Bool :=
  let seen := (bits order).testBit
  seeds.all seen && order.all fun i => (next i).all seen

/-- A full trace must include all seeds and successors of visited vertices. -/
def check (next : Nat → List Nat) (seeds order : List Nat) : Bool :=
  sound next seeds order && closed next seeds order

variable {next : Nat → List Nat} {seeds order : List Nat}

private theorem visits_cons {i : Nat} :
    visits next seeds (i :: order) = true ↔
    (i ∉ order ∧ (i ∈ seeds ∨ ∃ j ∈ order, i ∈ next j)) ∧ visits next seeds order = true := by
  simp only [visits, Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.testBit_or, bits_spec, targets_spec]

private theorem visits_spec (h : visits next seeds order = true) :
    order.Nodup ∧ ∀ i ∈ order, Reaches next seeds i := by
  induction order with
  | nil => simp
  | cons i earlier ih =>
    obtain ⟨⟨fresh, reason⟩, prev⟩ := visits_cons.mp h
    obtain ⟨nd, reach⟩ := ih prev
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · rcases reason with seed | ⟨k, hk, edge⟩
      · exact .seed seed
      · exact .step (reach k hk) edge
    · exact reach j old

theorem reaches_of_sound (h : sound next seeds order = true) (i : Nat) :
    i ∈ order → Reaches next seeds i :=
  fun mem => (visits_spec h).2 i (List.mem_reverse.mpr mem)

private theorem nodup_of_sound (h : sound next seeds order = true) : order.Nodup :=
  (List.reverse_perm order).nodup (visits_spec h).1

theorem nodup_of_check (h : check next seeds order = true) : order.Nodup :=
  nodup_of_sound (Bool.and_eq_true_iff.mp h).1

theorem exact_of_check (h : check next seeds order = true) (i : Nat) :
    i ∈ order ↔ Reaches next seeds i := by
  obtain ⟨valid, complete⟩ := Bool.and_eq_true_iff.mp h
  simp only [closed, Bool.and_eq_true_iff, List.all_eq_true, bits_spec] at complete
  refine ⟨reaches_of_sound valid i, ?_⟩
  intro path
  induction path with
  | seed mem => exact complete.1 _ mem
  | step _ edge ih => exact complete.2 _ ih _ edge

theorem order_independent {a b : List Nat}
    (ha : check next seeds a = true) (hb : check next seeds b = true) : a.Perm b :=
  (List.perm_ext_iff_of_nodup (nodup_of_check ha) (nodup_of_check hb)).mpr
    fun i => (exact_of_check ha i).trans (exact_of_check hb i).symm

private theorem extend (h : sound next seeds order = true)
    (miss : closed next seeds order = false) :
    ∃ i, sound next seeds (order ++ [i]) = true := by
  simp only [closed, Bool.and_eq_false_iff, List.all_eq_false, bits_spec,
    Bool.not_eq_true] at miss
  simp only [sound, List.reverse_append, List.reverse_singleton, List.singleton_append,
    visits_cons, List.mem_reverse]
  rcases miss with ⟨i, seed, fresh⟩ | ⟨j, old, i, edge, fresh⟩
  · exact ⟨i, ⟨fresh, .inl seed⟩, h⟩
  · exact ⟨i, ⟨fresh, .inr ⟨j, old, edge⟩⟩, h⟩

private theorem grow (next : Nat → List Nat) (seeds : List Nat) (n : Nat) :
    ∃ seen, sound next seeds seen = true ∧
      (closed next seeds seen = true ∨ n ≤ seen.length) := by
  induction n with
  | zero => exact ⟨[], rfl, .inr (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨seen, valid, progress⟩ := ih
    cases done : closed next seeds seen with
    | true => exact ⟨seen, valid, .inl done⟩
    | false =>
      obtain ⟨i, more⟩ := extend valid done
      have len := progress.resolve_left (Bool.eq_false_iff.mp done)
      exact ⟨seen ++ [i], more, .inr (by simpa using Nat.succ_le_succ len)⟩

/-- A finite cover of the reachable vertices suffices, even if the ambient graph
is infinite. Each failed closure check adds a distinct vertex from the cover. -/
theorem exists_of_finite {nodes : List Nat} (finite : ∀ i, Reaches next seeds i → i ∈ nodes) :
    ∃ order, check next seeds order = true := by
  obtain ⟨seen, valid, progress⟩ := grow next seeds (nodes.length + 1)
  have bound := (nodup_of_sound valid).length_le_of_subset (l₂ := nodes)
    (fun {j} mem => finite j (reaches_of_sound valid j mem))
  exact ⟨seen, Bool.and_eq_true_iff.mpr ⟨valid, progress.resolve_right (Nat.not_lt.mpr bound)⟩⟩

end Yulang.ReachCertificate
