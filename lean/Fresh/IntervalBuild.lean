import Fresh.IntervalChild

/-!
Assemble a candidate from forced heads. A repeated state on the active
path stops the descent. The finite universe is used only in the
termination proof, never enumerated by the executable algorithm.
-/
namespace Fresh.Interval
open Refine Small

private def selections : List I → List (List I)
  | [] => [[]]
  | x :: xs => let rest := selections xs; rest ++ rest.map (x :: ·)

private theorem selected (xs : List I) (f : I → Bool) : xs.filter f ∈ selections xs := by
  induction xs with
  | nil => simp [selections]
  | cons x xs ih => cases h : f x <;> simp [selections,List.filter,h,ih]

def Graph.space (g : Graph) :=
  (selections g.ns).flatMap fun l => (selections g.ns).map (Span.mk l)

theorem Graph.space_size (g : Graph) : g.space.length = 4 ^ g.ns.length := by
  have size (xs) : (selections xs).length = 2 ^ xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [selections,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
      omega
  simp only [Graph.space,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,size,← Nat.mul_pow]

theorem Graph.hi_length {g : Graph} {s} (m : s ∈ g.space) : s.hi.length ≤ g.ns.length := by
  have limit {xs ys : List I} (h : ys ∈ selections xs) : ys.length ≤ xs.length := by
    induction xs generalizing ys with
    | nil => simp [selections] at h; simp [h]
    | cons x xs ih =>
      rcases List.mem_append.mp h with old | next
      · exact Nat.le_succ_of_le (ih old)
      obtain ⟨p,e,rfl⟩ := List.mem_map.mp next
      exact Nat.succ_le_succ (ih e)
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp m
  obtain ⟨_,e,rfl⟩ := List.mem_map.mp h
  exact limit e

private theorem possible (g : Graph) (f h : I → Bool) :
    ⟨g.ns.filter f,g.ns.filter h⟩ ∈ g.space :=
  List.mem_flatMap.mpr ⟨_,selected _ f,List.mem_map.mpr ⟨_,selected _ h,rfl⟩⟩

theorem span_possible (g : Graph) (x) : g.span x ∈ g.space := possible _ _ _
theorem step_possible (g : Graph) (s neg) : g.step s neg ∈ g.space := possible _ _ _

def Graph.remaining (g : Graph) (seen : List Span) :=
  g.space.filter fun s => decide (s ∉ seen)

theorem Graph.decrease {g : Graph} {s : Span} {seen : List Span}
    (m : s ∈ g.space) (fresh : s ∉ seen) :
    (g.remaining (s::seen)).length < (g.remaining seen).length := by
  have eq : g.remaining (s::seen) = (g.remaining seen).filter (fun x => decide (x ≠ s)) := by
    rw [Graph.remaining,Graph.remaining,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp
  rw [eq]
  have mem : s ∈ g.remaining seen := List.mem_filter.mpr ⟨m,decide_eq_true fresh⟩
  simp_wf
  exact mem

/-- A cycle or a clash can leave a placeholder in the candidate.
    Only an independently checked assignment is returned by solve. -/
def Graph.build (g : Graph) (seen : List Span) (s : Span) (_m : s ∈ g.space) : Input :=
  if s ∈ seen then .any else
  match s.hi with
  | .atom b :: _ => .atom b
  | .field k _ :: _ => .field k (g.build (s::seen) (g.step s false) (step_possible _ _ _))
  | .arr .. :: _ =>
    .arr (g.build (s::seen) (g.step s true) (step_possible _ _ _))
      (g.build (s::seen) (g.step s false) (step_possible _ _ _))
  | _ => .any
termination_by (g.remaining seen).length
decreasing_by all_goals exact Graph.decrease _m (by assumption)

def Graph.entry (g : Graph) (i : Nat) :=
  g.build [] (g.span (.hole i)) (span_possible _ _)

/-- Materialize one entry per occurring variable. Identifiers need not
    be consecutive, and a large identifier does not allocate extra slots. -/
def Graph.table (g : Graph) :=
  g.ns.filterMap fun t => match t with
    | .hole i => some (i,g.entry i)
    | _ => none

def Graph.candidate (g : Graph) : Assignment :=
  let table := g.table
  fun i => (table.lookup i).getD .any

theorem lookup_entry {g : Graph} {i : Nat} (mem : I.hole i ∈ g.ns) :
    g.candidate i = g.entry i := by
  letI : ReflBEq Nat := (inferInstance : LawfulBEq Nat).toReflBEq
  unfold Graph.candidate Graph.table
  generalize g.ns = ns at mem ⊢
  induction ns with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | hole j =>
      by_cases same : i = j
      · subst j; simp
      · simp only [List.filterMap_cons,List.lookup_cons,show (i == j) = false by simp [same]]
        exact ih ((List.mem_cons.mp mem).resolve_left (by simp [same]))
    | _ => simp at mem; exact ih mem

def Forces (s : Span) (h : Input) :=
  s.hi ≠ [] ∧ ∀ b ∈ s.hi, tag b = h

def Built (g : Graph) (s : Span) : Input → Prop
  | .any => s.hi = []
  | .atom b => Forces s (.atom b)
  | .field k x => Forces s (.field k .any) ∧ Built g (g.step s false) x
  | .arr a b => Forces s (.arr .any .any) ∧ Built g (g.step s true) a ∧ Built g (g.step s false) b

private instance (s : Span) (h : Input) : Decidable (Forces s h) := by
  unfold Forces
  infer_instance

private instance builtDec (g : Graph) (s : Span) (x : Input) : Decidable (Built g s x) := by
  match x with
  | .any | .atom _ => unfold Built; infer_instance
  | .field k t =>
    rw [Built]
    letI := builtDec g (g.step s false) t
    infer_instance
  | .arr a b =>
    rw [Built]
    letI := builtDec g (g.step s true) a
    letI := builtDec g (g.step s false) b
    infer_instance
termination_by structural x

variable {g : Graph} {s : Span} {ρ : Assignment} {x : Input}

theorem Fits.forces (fit : Fits ρ s x) (active : s.hi ≠ []) : Forces s (head x) :=
  ⟨active,fun _ mem => (fit.upper mem).1.symm⟩

/-- On a satisfiable path choose a witness of minimal size for the
    current bounds. Each required child then has a strictly smaller
    witness, so the same state cannot occur again. -/
theorem build_ok {s : Span} {x : Input} (ok : Satisfies g.edges ρ) (fit : Fits ρ s x) (m : s ∈ g.space)
    (seen : List Span)
    (avoid : ∀ t ∈ seen, ∀ y, sizeOf y ≤ sizeOf x → Fits ρ t y → False) :
    Built g s (g.build seen s m) := by
  apply Decidable.byContradiction
  intro bad
  have minimal (y : Input) (lt : sizeOf y < sizeOf x) (fy : Fits ρ s y) : False :=
    bad (build_ok ok fy m seen (fun t ht u le => avoid t ht u (by omega)))
  have fresh : s ∉ seen := fun mem => avoid s mem x (Nat.le_refl _) fit
  have descend (t : Span) (mt : t ∈ g.space) (y : Input)
      (lt : sizeOf y < sizeOf x) (fy : Fits ρ t y) :
      Built g t (g.build (s::seen) t mt) := by
    apply build_ok ok fy
    intro r hr z le fz
    rcases List.mem_cons.mp hr with rfl | h
    · exact minimal z (by omega) fz
    · exact avoid r h z (by omega) fz
  apply bad
  rw [Graph.build,ite_eq_right fresh]
  cases eq : s.hi with
  | nil => exact eq
  | cons b bs =>
    have hb : b ∈ s.hi := by rw [eq]; exact List.mem_cons_self
    obtain ⟨same,live⟩ := fit.upper hb
    have force := fit.forces (by rw [eq]; simp)
    have step := Fits.step ok fit live
    cases b <;> cases x <;> simp [head,tag] at same live
    · subst_vars; exact force
    · subst_vars
      exact ⟨force,descend _ _ _ (by simp [out]; omega) step.1⟩
    · exact ⟨force,descend _ _ _ (by simp [arg]; omega) step.2,
        descend _ _ _ (by simp [out]; omega) step.1⟩
termination_by sizeOf x

end Fresh.Interval
