import Yulang.SequenceBounds

/-!
# Sources of a sequence inside a join (§6.5)

An edge points from a join back to one of its possible sources. Roots are
the alternatives to be compared at one position. A vertex may have many
predecessors, be reached by several routes, or lie on a cycle. The shape
analysis selects which vertices to expand and which supply whole sequences.

The finite queue uses one unit of fuel per occurrence removed. It adds the
edges of each vertex at most once. We prove exactness and a sufficient bound
on fuel, then relate the result to the interval of the selected sequences.
-/
namespace Yulang.SequenceSources

abbrev Edge := Nat × Nat

def children (edges : List Edge) (x : Nat) :=
  (edges.filter fun e => e.1 == x).map Prod.snd

theorem child_iff (edges : List Edge) (x y : Nat) :
    y ∈ children edges x ↔ (x,y) ∈ edges := by
  simp only [children,List.mem_map,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨⟨a,b⟩,⟨h,ha⟩,hb⟩ => by
    change a = x at ha
    change b = y at hb
    subst a b
    exact h, fun h => ⟨(x,y),⟨h,rfl⟩,rfl⟩⟩

inductive Reached (edges : List Edge) (roots : List Nat) : Nat → Prop where
  | start {x} (h : x ∈ roots) : Reached edges roots x
  | step {x y} (p : Reached edges roots x) (h : (x,y) ∈ edges) : Reached edges roots y

def scan (edges : List Edge) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n+1, x :: rest, seen =>
    if x ∈ seen then scan edges n rest seen
    else scan edges n (rest ++ children edges x) (x :: seen)

def reserve (edges : List Edge) (seen : List Nat) :=
  (edges.filter fun e => e.1 ∉ seen).length

theorem reserve_step (edges : List Edge) (seen : List Nat) (x : Nat) (fresh : x ∉ seen) :
    (children edges x).length + reserve edges (x :: seen) = reserve edges seen := by
  simp only [children, reserve, List.length_map]
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filter_cons, beq_iff_eq, decide_eq_true_eq]
    by_cases same : e.1 = x
    · have new : e.1 ∉ seen := same ▸ fresh
      have present : e.1 ∈ x :: seen := by simp [same]
      rw [ite_eq_left same, ite_eq_right (fun absent => absent present), ite_eq_left new]
      simp only [List.length_cons]
      omega
    · have eq : (e.1 ∉ x :: seen) = (e.1 ∉ seen) := by simp [same]
      rw [ite_eq_right same]
      simp only [eq]
      split
      · simp only [List.length_cons]
        omega
      · exact ih

theorem enough (edges : List Edge) (fuel : Nat) (queue seen : List Nat)
    (bound : queue.length + reserve edges seen ≤ fuel) :
    ∃ out, scan edges fuel queue seen = some out := by
  induction fuel generalizing queue seen with
  | zero =>
    cases queue with
    | nil => exact ⟨_, rfl⟩
    | cons => simp only [List.length_cons] at bound; omega
  | succ n ih =>
    cases queue with
    | nil => exact ⟨_, rfl⟩
    | cons x rest =>
      rw [scan]
      simp only [List.length_cons] at bound
      split
      · exact ih _ _ (by omega)
      · rename_i fresh
        apply ih
        rw [List.length_append, Nat.add_assoc, reserve_step _ _ _ fresh]
        omega

def Active (queue seen : List Nat) (x : Nat) := x ∈ queue ∨ x ∈ seen

structure State (edges : List Edge) (roots queue seen : List Nat) : Prop where
  start : ∀ x ∈ roots, Active queue seen x
  sound : ∀ x, Active queue seen x → Reached edges roots x
  step : ∀ x ∈ seen, ∀ y, (x,y) ∈ edges → Active queue seen y

variable {edges : List Edge} {roots rest seen : List Nat} {x : Nat}

theorem State.skip (s : State edges roots (x :: rest) seen) (old : x ∈ seen) :
    State edges roots rest seen := by
  have keep (y) (h : Active (x :: rest) seen y) : Active rest seen y := by
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr old
      · exact .inl h
    · exact .inr h
  exact ⟨fun y hy => keep y (s.start y hy), fun y h =>
    s.sound y (h.imp_left (List.mem_cons_of_mem _)),
    fun a ha b e => keep b (s.step a ha b e)⟩

theorem State.expand (s : State edges roots (x :: rest) seen) :
    State edges roots (rest ++ children edges x) (x :: seen) := by
  have keep (y) (h : Active (x :: rest) seen y) :
      Active (rest ++ children edges x) (x :: seen) y := by
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr (by simp)
      · exact .inl (List.mem_append_left _ h)
    · exact .inr (List.mem_cons_of_mem _ h)
  have atX := s.sound x (.inl (by simp))
  refine ⟨fun y hy => keep y (s.start y hy), ?_, ?_⟩
  · intro y h
    rcases h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact s.sound y (.inl (List.mem_cons_of_mem _ h))
      · exact .step atX ((child_iff ..).mp h)
    · rcases List.mem_cons.mp h with rfl|h
      · exact atX
      · exact s.sound y (.inr h)
  · intro a ha b e
    rcases List.mem_cons.mp ha with rfl|h
    · exact .inl (List.mem_append_right _ ((child_iff ..).mpr e))
    · exact keep b (s.step a h b e)

theorem State.finish {queue out : List Nat} {fuel : Nat}
    (s : State edges roots queue seen) (ok : scan edges fuel queue seen = some out) :
    State edges roots [] out := by
  induction fuel generalizing queue seen with
  | zero =>
    cases queue with
    | nil => simp only [scan,Option.some.injEq] at ok; exact ok ▸ s
    | cons => simp [scan] at ok
  | succ n ih =>
    cases queue with
    | nil => simp only [scan,Option.some.injEq] at ok; exact ok ▸ s
    | cons =>
      rw [scan] at ok
      split at ok
      · exact ih (s.skip ‹_›) ok
      · exact ih s.expand ok

theorem scan_iff {fuel : Nat} {out : List Nat}
    (ok : scan edges fuel roots [] = some out) (y : Nat) :
    y ∈ out ↔ Reached edges roots y := by
  have init : State edges roots roots [] := by
    refine ⟨fun a ha => .inl ha, ?_, by simp⟩
    intro a ha
    exact .start (by simpa [Active] using ha)
  have done := init.finish ok
  refine ⟨fun h => done.sound y (.inr h), ?_⟩
  intro p
  induction p with
  | start h => simpa [Active] using done.start _ h
  | step _ e ih => simpa [Active] using done.step _ ih _ e

theorem complete (edges : List Edge) (roots : List Nat) :
    ∃ out, scan edges (roots.length + edges.length) roots [] = some out ∧
      ∀ y, y ∈ out ↔ Reached edges roots y := by
  obtain ⟨out,h⟩ := enough edges (roots.length + edges.length) roots []
    (Nat.add_le_add_left (List.length_filter_le ..) _)
  exact ⟨out,h,scan_iff h⟩

/-- The report can contain duplicates and order the same sources differently.
We compare sets of representatives. The heads label whole sequences. -/
def check (edges : List Edge) (roots heads picked : List Nat) : Bool :=
  match scan edges (roots.length + edges.length) roots [] with
  | none => false
  | some out =>
    let selected := out.filter heads.contains
    selected.all picked.contains && picked.all selected.contains

theorem check_iff (edges : List Edge) (roots heads picked : List Nat) :
    check edges roots heads picked = true ↔
      ∀ y, y ∈ picked ↔ Reached edges roots y ∧ y ∈ heads := by
  obtain ⟨out,ok,exactly⟩ := complete edges roots
  rw [check,ok]
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.mem_filter,exactly]
  exact ⟨fun ⟨left,right⟩ y => ⟨right y,left y⟩,
    fun h => ⟨fun y => (h y).mpr,fun y => (h y).mp⟩⟩

open SequenceBounds (Source Frame Fits Whole Indexed lower upper)
open CommonNominalCarrier (Ty Equivalent)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

variable {heads picked : List Nat} (name : Nat) (fs : List Frame) (σ : Nat → Source)
  (reads : List Source) (uses : List Ty)

def Accepts (edges : List Edge) (roots heads : List Nat) (a : Ty) :=
  (∀ y, Reached edges roots y → y ∈ heads → Whole name fs (σ y) .list a) ∧
    (∀ s ∈ reads, Indexed name fs s a) ∧ ∀ u ∈ uses, a ⊑ u

theorem fits_iff (cert : check edges roots heads picked = true) (a : Ty) :
    Accepts name fs σ reads uses edges roots heads a ↔
    Fits name fs (picked.map σ) reads uses a := by
  have h := (check_iff ..).mp cert
  simp only [Accepts,Fits,List.forall_mem_map,h,and_imp]

/-- The interval computed from a checked report has a solution precisely
when the type admits all reachable whole sequences and the stated uses. -/
theorem interval_iff (cert : check edges roots heads picked = true) :
    (∃ a, Accepts name fs σ reads uses edges roots heads a) ↔
    lower (picked.map σ) reads ⊑ upper (picked.map σ) uses := by
  simp only [fits_iff name fs σ reads uses cert]
  exact SequenceBounds.interval_iff ..

/-- No choice of extra alternatives or upper bounds can mask a conflict
between two established sequences, at any distance from the roots. -/
theorem conflict (cert : check edges roots heads picked = true)
    {y : Nat} (rx : Reached edges roots x) (hx : x ∈ heads)
    (ry : Reached edges roots y) (hy : y ∈ heads)
    (bad : ¬ Equivalent (σ x).2 (σ y).2) :
    (¬ ∃ a, Accepts name fs σ reads uses edges roots heads a) ∧
    ¬ lower (picked.map σ) reads ⊑ upper (picked.map σ) uses := by
  rw [← interval_iff name fs σ reads uses cert, and_self]
  rintro ⟨a,all⟩
  apply bad
  apply (SequenceBounds.fixed_pair_iff name fs (σ x) (σ y)).mp
  exact ⟨a, by simpa using And.intro (all.1 x rx hx) (all.1 y ry hy),
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end Yulang.SequenceSources
