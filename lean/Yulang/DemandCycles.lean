import Yulang.ConstructorCycles

/-!
# Restricting the occurs check to descendants of marked heads

Mark a live class after every merge, including a merge with a free
class. Among unchanged singleton heads the original port number is
a strict rank, except at marked constructors. The rank need not agree
with slot allocation order. Free endpoints terminate walks.
-/
namespace Yulang.UnifiedInference.DemandCycles

open ConstructorCycles

def Live (s : Slots) (x : Nat) := ∃ i, s x = some i

/-- Redirect the members of y to x. Whenever x has a slot after a
merge mark it, even when it already had that slot before the merge. -/
inductive History (initial : Slots) : Slots → (Nat → Nat) → (Nat → Prop) → Prop
  | start : History initial initial id (fun _ => False)
  | join {s rep marked} (x y : Nat) : History initial s rep marked →
      History initial (merge s x y) (fun a => if rep a = y then x else rep a)
        (fun z => marked z ∨ z = x ∧ Live (merge s x y) z)

variable {initial s : Slots} {rep : Nat → Nat} {marked seed conflict : Nat → Prop}
  {e : Edges} {x y : Nat}

theorem History.unique (h : History initial s rep marked) (u : Unique initial) :
    Unique s := by
  induction h with
  | start => exact u
  | join x y _ ih => exact ConstructorCycles.unique ih x y

/-- An unmarked live class contains no other original port, and still
uses the original slot. -/
theorem History.singleton (h : History initial s rep marked)
    {a i : Nat} (head : s (rep a) = some i) (clean : ¬ marked (rep a)) :
    rep a = a ∧ initial a = some i := by
  induction h with
  | start => exact ⟨rfl, head⟩
  | @join s rep marked x y _ ih =>
    have ne : (if rep a = y then x else rep a) ≠ x :=
      fun eq => clean (.inr ⟨eq, i, head⟩)
    have ny : rep a ≠ y := fun eq => ne (ite_eq_left eq)
    simp only [ite_eq_right ny] at head clean ne ⊢
    rw [merge, ite_eq_right ny, ite_eq_right ne] at head
    exact ih head (fun m => clean (.inl m))

def Cause (marked product conflict : Nat → Prop) (raw : Edges) (x : Nat) :=
  marked x ∨ product x ∨ conflict x ∨ ∃ a, raw x a ∧ x ≤ a

/-- A rank is needed only if the target is live. -/
def Falls (s : Slots) (e : Edges) (seed : Nat → Prop) :=
  ∀ x y, e x y → Live s y → ¬seed x → ¬seed y → y < x

/-- Only unchanged heads need a correspondence of their final children
to the initial child list. Products may gain fields, merged heads can
change completely, and no condition is imposed on their edges. -/
theorem falls (h : History initial s rep marked) (cover : Covered s e)
    (raw : Edges) (product conflict : Nat → Prop)
    (mark : ∀ i, Live s i → Cause marked product conflict raw i → seed i)
    (old : ∀ i j, e i j → ¬ marked i → ¬ product i → ¬ conflict i →
      ∃ a b, rep a = i ∧ rep b = j ∧ raw a b) :
    Falls s e seed := by
  intro i j edge live ci cj
  have left : ¬Cause marked product conflict raw i :=
    fun m => ci (mark _ (cover _ _ edge) m)
  have lm : ¬marked i := fun m => left (.inl m)
  have rm : ¬marked j := fun m => cj (mark _ live (.inl m))
  obtain ⟨a, b, rfl, rfl, initialEdge⟩ := old i j edge lm
    (fun p => left (.inr (.inl p))) (fun c => left (.inr (.inr (.inl c))))
  obtain ⟨_, ha⟩ := cover _ _ edge
  obtain ⟨_, hb⟩ := live
  have ea := (h.singleton ha lm).1
  have eb := (h.singleton hb rm).1
  rw [ea] at left
  rw [ea, eb]
  exact Nat.lt_of_not_ge fun ge => left (.inr (.inr (.inr ⟨b, initialEdge, ge⟩)))

private theorem append {z : Nat} (first : Walk e x y) (last : Walk e y z) : Walk e x z := by
  induction first with
  | single edge => exact .step edge last
  | step edge _ ih => exact .step edge (ih last)

/-- An unmarked-to-unmarked walk either drops in rank or passes a seed. -/
theorem descend (cover : Covered s e) (rank : Falls s e seed)
    (walk : Walk e x y) (last : Live s y) (hx : ¬seed x) (hy : ¬seed y) :
    y < x ∨ ∃ z, seed z ∧ Walk e x z ∧ Walk e z y := by
  induction walk with
  | single edge => exact .inl (rank _ _ edge last hx hy)
  | @step x y z edge tail ih =>
    by_cases hit : seed y
    · exact .inr ⟨y, hit, .single edge, tail⟩
    rcases ih last hit hy with lt | ⟨w, sw, pre, post⟩
    · exact .inl (Nat.lt_trans lt (rank _ _ edge (start cover tail) hx hit))
    · exact .inr ⟨w, sw, .step edge pre, post⟩

/-- Rotate a cycle to a marked vertex. No traversal in the reverse
direction is required. -/
theorem rotate (cover : Covered s e) (rank : Falls s e seed) (w : Walk e x x) :
    ∃ z, seed z ∧ Walk e z z := by
  by_cases hit : seed x
  · exact ⟨x, hit, w⟩
  rcases descend cover rank w (start cover w) hit hit with lt | ⟨z, sz, pre, post⟩
  · exact False.elim ((Nat.lt_irrefl _) lt)
  · exact ⟨z, sz, append post pre⟩

/-- Slot numbers in the final image of the chosen classes. -/
def roots (s : Slots) (seed : Nat → Prop) (i : Nat) :=
  ∃ x, seed x ∧ s x = some i

def reachable (e : Edges) (seed : Nat → Prop) (x : Nat) :=
  seed x ∨ ∃ i, seed i ∧ Walk e i x

def cone (e : Edges) (seed : Nat → Prop) : Edges :=
  fun x y => reachable e seed x ∧ reachable e seed y ∧ e x y

theorem inside (w : Walk e x y) (seen : reachable e seed x) :
    Walk (cone e seed) x y := by
  have advance {a b} (p : reachable e seed a) (edge : e a b) : reachable e seed b := by
    rcases p with hit | ⟨i, si, trace⟩
    · exact .inr ⟨_, hit, .single edge⟩
    · exact .inr ⟨_, si, append trace (.single edge)⟩
  induction w with
  | single edge => exact .single ⟨seen, advance seen edge, edge⟩
  | step edge _ ih =>
    have next := advance seen edge
    exact .step ⟨seen, next, edge⟩ (ih next)

theorem roots_iff (uniq : Unique s) (cover : Covered s e) (rank : Falls s e seed) :
    Loop e ↔ ∃ i, roots s seed i ∧ Walk (sparse s e) i i := by
  constructor
  · rintro ⟨x, w⟩
    obtain ⟨z, marked, cycle⟩ := rotate cover rank w
    obtain ⟨i, slot⟩ := start cover cycle
    exact ⟨i, ⟨z, marked, slot⟩, project cover cycle slot slot⟩
  · rintro ⟨i, _, w⟩
    exact (ConstructorCycles.exact_iff uniq cover).mp ⟨i, w⟩

/-- Only descendants of seed slots need cycle detection. An arbitrary
number of additional seeds is harmless. -/
theorem sparse_iff (uniq : Unique s) (cover : Covered s e) (rank : Falls s e seed) :
    Loop (cone (sparse s e) (roots s seed)) ↔ Loop e := by
  constructor
  · intro loop
    exact (ConstructorCycles.exact_iff uniq cover).mp
      (later id (fun _ _ h => h.2.2) loop)
  · intro loop
    obtain ⟨i, root, w⟩ := (roots_iff uniq cover rank).mp loop
    exact ⟨i, inside w (.inl root)⟩

/-- A conflicting head need not have any outgoing edge. Test it
independently of reachability, even if it is a leaf. -/
theorem reject_iff (uniq : Unique s) (cover : Covered s e) (rank : Falls s e seed)
    (bad : ∀ x, conflict x → Live s x ∧ seed x) :
    (Loop e ∨ ∃ x, conflict x) ↔
      Loop (cone (sparse s e) (roots s seed)) ∨
        ∃ i, roots s seed i ∧ roots s conflict i := by
  rw [sparse_iff uniq cover rank]
  apply or_congr_right
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨i, slot⟩, marked⟩ := bad _ hx
    exact ⟨i, ⟨x, marked, slot⟩, x, hx, slot⟩
  · rintro ⟨_, _, x, hx, _⟩
    exact ⟨x, hx⟩

theorem no_seeds (uniq : Unique s) (cover : Covered s e) (rank : Falls s e seed)
    (bad : ∀ x, conflict x → Live s x ∧ seed x) (none : ∀ i, ¬ roots s seed i) :
    ¬Loop e ∧ ¬∃ x, conflict x := by
  constructor
  · intro loop
    obtain ⟨i, root, _⟩ := (roots_iff uniq cover rank).mp loop
    exact none i root
  · rintro ⟨x, hx⟩
    obtain ⟨⟨i, slot⟩, marked⟩ := bad _ hx
    exact none i ⟨x, marked, slot⟩

/-- End-to-end graph criterion. The correspondence of constructor
children on untouched heads is the only edge preservation premise. -/
theorem check_iff (h : History initial s rep marked) (uniq : Unique initial)
    (cover : Covered s e) (raw : Edges) (product conflict : Nat → Prop)
    (mark : ∀ i, Live s i → Cause marked product conflict raw i → seed i)
    (old : ∀ i j, e i j → ¬ marked i → ¬ product i → ¬ conflict i →
      ∃ a b, rep a = i ∧ rep b = j ∧ raw a b)
    (bad : ∀ i, conflict i → Live s i) :
    (Loop e ∨ ∃ x, conflict x) ↔
      Loop (cone (sparse s e) (roots s seed)) ∨
        ∃ i, roots s seed i ∧ roots s conflict i :=
  reject_iff (h.unique uniq) cover (falls h cover raw product conflict mark old)
    fun i c => ⟨bad i c, mark i (bad i c) (.inr (.inr (.inl c)))⟩

end Yulang.UnifiedInference.DemandCycles
