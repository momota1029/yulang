import Yulang.GeneralDeclarativeI65I74OriginalG03bWireCheck566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open GeneralDeclarativeCaptureClosure320 (withOrdinary)
open GeneralDeclarativeMergeCenters324 (centerPair)

/-- Grouped lists before the insertion point; origin ordinals are still
inside the marks, not equal to this combined-array length. -/
def preComparisonPrefix566 (s : RawState565) : List RawEdge565 :=
  s.normal.intervals.zipIdx.map intervalEdge566 ++
    s.normal.ordinary.zipIdx.filterMap comparisonEdge566

def unchangedEquationSuffix566 (s : RawState565) : List RawEdge565 :=
  s.equations.zipIdx.flatMap aliasEdges566 ++
    s.equations.zipIdx.flatMap structuralEdges566

def pairAtRawAppend566 (s : RawState565) (a b : Nat) : List RawEdge565 :=
  [⟨b,a,.comparison s.normal.ordinary.length⟩,
    ⟨a,b,.comparison (s.normal.ordinary.length+1)⟩]

theorem freshEdges566_split (s : RawState565) :
    freshEdges566 s = preComparisonPrefix566 s ++ unchangedEquationSuffix566 s := by
  simp [freshEdges566,preComparisonPrefix566,unchangedEquationSuffix566,List.append_assoc]

/-- The actual handoff adds exactly the two comparison occurrences,
without altering raw aliases, structural slots, or the interval prefix. -/
theorem freshEdges_at_pair_application566 (s : RawState565) (a b : Nat) :
    freshEdges566 (withOrdinary s (centerPair a b)) =
      preComparisonPrefix566 s ++ (pairAtRawAppend566 s a b ++ unchangedEquationSuffix566 s) := by
  simp [freshEdges566,preComparisonPrefix566,unchangedEquationSuffix566,pairAtRawAppend566,
    withOrdinary,centerPair,comparisonEdge566,List.zipIdx_append,List.zipIdx_cons,
    List.append_assoc]

def shiftOldSlot566 (s : RawState565) (i : Nat) : Nat :=
  if i < (preComparisonPrefix566 s).length then i else i+2

theorem getElem?_insert_two566 {pre tail : List α} {a b r : α} {i : Nat}
    (found : (pre ++ tail)[i]? = some r) :
    (pre ++ ([a,b] ++ tail))[if i < pre.length then i else i+2]? = some r := by
  by_cases h : i < pre.length
  · rw [ite_eq_left h,List.getElem?_append_left h]
    rwa [List.getElem?_append_left h] at found
  · have ge : pre.length ≤ i := by omega
    have ge₂ : pre.length ≤ i+2 := by omega
    rw [ite_eq_right h,List.getElem?_append_right ge₂]
    rw [List.getElem?_append_right ge] at found
    have offset : i+2-pre.length = (i-pre.length)+2 := by omega
    rw [offset]
    simpa using found

theorem shiftOldSlot566_exact (s : RawState565) (a b : Nat) {i : Nat} {e : RawEdge565}
    (old : (freshEdges566 s)[i]? = some e) :
    (freshEdges566 (withOrdinary s (centerPair a b)))[shiftOldSlot566 s i]? = some e := by
  rw [freshEdges566_split] at old
  rw [freshEdges_at_pair_application566]
  exact getElem?_insert_two566 old

def renameReturnHop566 (f : Nat → Nat) : ReturnHop565 → ReturnHop565
  | .alias i => .alias (f i)
  | .structural i => .structural (f i)
  | .pairedBounds there back => .pairedBounds (there.map f) (back.map f)

theorem rename_bound_slots566 {g h : FreshAfterGraph565} {r t : Nat} {wire : List Nat}
    (rename : Nat → Nat)
    (preserves : ∀ (i : Nat) (e : RawEdge565), g.edges[i]? = some e → h.edges[rename i]? = some e)
    (path : ListedBoundWalk565 g r t wire) :
    ListedBoundWalk565 h r t (wire.map rename) := by
  induction path with
  | nil n => exact .nil n
  | cons atSlot good _ rest => exact .cons (preserves _ _ atSlot) good rest

theorem rename_return_slots566 {g h : FreshAfterGraph565} {r t : Nat} {strict : Bool}
    {wire : List ReturnHop565} (rename : Nat → Nat)
    (preserves : ∀ (i : Nat) (e : RawEdge565), g.edges[i]? = some e → h.edges[rename i]? = some e)
    (path : ListedReturnWalk565 g r t strict wire) :
    ListedReturnWalk565 h r t strict (wire.map (renameReturnHop566 rename)) := by
  induction path with
  | nil n => exact .nil n
  | alias atSlot _ rest => exact .alias (preserves _ _ atSlot) rest
  | pairedBounds there back _ rest =>
    exact .pairedBounds (rename_bound_slots566 rename preserves there)
      (rename_bound_slots566 rename preserves back) rest
  | structural atSlot _ rest => exact .structural (preserves _ _ atSlot) rest

/-- Old positive evidence survives by explicitly shifting every actual
edge coordinate, including both ends of each paired-bound witness.
Reusing unchanged edge-list indices, or an old negative label, is not
justified by this positive transport. -/
theorem checked_positive_transports_at_pair566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (a b i : Nat) (wire : List ReturnHop565)
    (old : checkOriginalReturn566 (readFreshAfterGraph566 parent s) i wire = true) :
    checkOriginalReturn566 (readFreshAfterGraph566 parent (withOrdinary s (centerPair a b))) i
      (wire.map (renameReturnHop566 (shiftOldSlot566 s))) = true := by
  obtain ⟨q,point,atSlot,path⟩ := (checkOriginalReturn566_exact _ _ _).mp old
  apply (checkOriginalReturn566_exact _ _ _).mpr
  exact ⟨q,point,atSlot,rename_return_slots566 (shiftOldSlot566 s)
    (fun _ _ found => shiftOldSlot566_exact s a b found) path⟩

def unshiftRetainedSlot566 (s : RawState565) (i : Nat) : Nat :=
  if i < (preComparisonPrefix566 s).length then i else i-2

def RetainedSlot566 (s : RawState565) (i : Nat) : Prop :=
  i < (preComparisonPrefix566 s).length ∨ (preComparisonPrefix566 s).length+2 ≤ i

theorem getElem?_erase_two566 {pre tail : List α} {a b r : α} {i : Nat}
    (h : i < pre.length ∨ pre.length+2 ≤ i)
    (found : (pre ++ ([a,b] ++ tail))[i]? = some r) :
    (pre ++ tail)[if i < pre.length then i else i-2]? = some r := by
  rcases h with h|h
  · rw [ite_eq_left h,List.getElem?_append_left h]
    rwa [List.getElem?_append_left h] at found
  · have notLt : ¬ i < pre.length := by omega
    have ge : pre.length ≤ i := by omega
    have ge₂ : pre.length ≤ i-2 := by omega
    rw [ite_eq_right notLt,List.getElem?_append_right ge₂]
    rw [List.getElem?_append_right ge] at found
    have offset : i-pre.length = (i-2-pre.length)+2 := by omega
    rw [offset] at found
    simpa using found

theorem unshiftRetainedSlot566_exact (s : RawState565) (a b : Nat) {i : Nat} {e : RawEdge565}
    (kept : RetainedSlot566 s i)
    (after : (freshEdges566 (withOrdinary s (centerPair a b)))[i]? = some e) :
    (freshEdges566 s)[unshiftRetainedSlot566 s i]? = some e := by
  rw [freshEdges_at_pair_application566] at after
  rw [freshEdges566_split]
  exact getElem?_erase_two566 kept after

def returnHopSlots566 : ReturnHop565 → List Nat
  | .alias slot | .structural slot => [slot]
  | .pairedBounds there back => there ++ back

theorem rename_bound_slots_local566 {g h : FreshAfterGraph565} {r t : Nat} {wire : List Nat}
    (rename : Nat → Nat) (eligible : Nat → Prop)
    (preserves : ∀ (i : Nat) (e : RawEdge565), eligible i →
      g.edges[i]? = some e → h.edges[rename i]? = some e)
    (path : ListedBoundWalk565 g r t wire) (all : ∀ i ∈ wire, eligible i) :
    ListedBoundWalk565 h r t (wire.map rename) := by
  induction path with
  | nil n => exact .nil n
  | cons atSlot good _ rest =>
    exact .cons (preserves _ _ (all _ List.mem_cons_self) atSlot) good
      (rest (fun i found => all i (List.mem_cons_of_mem _ found)))

theorem rename_return_slots_local566 {g h : FreshAfterGraph565} {r t : Nat} {strict : Bool}
    {wire : List ReturnHop565} (rename : Nat → Nat) (eligible : Nat → Prop)
    (preserves : ∀ (i : Nat) (e : RawEdge565), eligible i →
      g.edges[i]? = some e → h.edges[rename i]? = some e)
    (path : ListedReturnWalk565 g r t strict wire)
    (all : ∀ i ∈ wire.flatMap returnHopSlots566, eligible i) :
    ListedReturnWalk565 h r t strict (wire.map (renameReturnHop566 rename)) := by
  induction path with
  | nil n => exact .nil n
  | alias atSlot _ rest =>
    exact .alias (preserves _ _ (all _ (by simp [returnHopSlots566])) atSlot)
      (rest (fun _ found => all _ (List.mem_append_right _ found)))
  | pairedBounds there back _ rest =>
    exact .pairedBounds
      (rename_bound_slots_local566 rename eligible preserves there
        (fun _ found => all _ (List.mem_append_left _ (List.mem_append_left _ found))))
      (rename_bound_slots_local566 rename eligible preserves back
        (fun _ found => all _ (List.mem_append_left _ (List.mem_append_right _ found))))
      (rest (fun _ found => all _ (List.mem_append_right _ found)))
  | structural atSlot _ rest =>
    exact .structural (preserves _ _ (all _ (by simp [returnHopSlots566])) atSlot)
      (rest (fun _ found => all _ (List.mem_append_right _ found)))

theorem checked_after_on_retained_slots_transports_back566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (a b i : Nat) (wire : List ReturnHop565)
    (checked : checkOriginalReturn566 (readFreshAfterGraph566 parent (withOrdinary s (centerPair a b))) i wire = true)
    (all : ∀ slot ∈ wire.flatMap returnHopSlots566, RetainedSlot566 s slot) :
    checkOriginalReturn566 (readFreshAfterGraph566 parent s) i
      (wire.map (renameReturnHop566 (unshiftRetainedSlot566 s))) = true := by
  obtain ⟨q,point,atRequest,listed⟩ := (checkOriginalReturn566_exact _ _ _).mp checked
  apply (checkOriginalReturn566_exact _ _ _).mpr
  exact ⟨q,point,atRequest,rename_return_slots_local566 (unshiftRetainedSlot566 s) (RetainedSlot566 s)
    (fun _ _ kept found => unshiftRetainedSlot566_exact s a b kept found) listed all⟩

/-- If this same original request gains a positive wire, every accepted
after wire really uses one of the two newly inserted comparison slots.
Absence here is a precondition in this theorem, never a language output. -/
theorem newly_positive_names_inserted_comparison566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (a b i : Nat) (wire : List ReturnHop565)
    (oldNone : ∀ oldWire, checkOriginalReturn566 (readFreshAfterGraph566 parent s) i oldWire ≠ true)
    (checked : checkOriginalReturn566 (readFreshAfterGraph566 parent (withOrdinary s (centerPair a b))) i wire = true) :
    (preComparisonPrefix566 s).length ∈ wire.flatMap returnHopSlots566 ∨
    (preComparisonPrefix566 s).length+1 ∈ wire.flatMap returnHopSlots566 := by
  let k := (preComparisonPrefix566 s).length
  by_cases first : k ∈ wire.flatMap returnHopSlots566
  · exact Or.inl first
  by_cases second : k+1 ∈ wire.flatMap returnHopSlots566
  · exact Or.inr second
  have all : ∀ slot ∈ wire.flatMap returnHopSlots566, RetainedSlot566 s slot := by
    intro slot atWire
    have neq₀ : slot ≠ k := fun e => first (e ▸ atWire)
    have neq₁ : slot ≠ k+1 := fun e => second (e ▸ atWire)
    change slot < k ∨ k+2 ≤ slot
    omega
  exact (oldNone _ (checked_after_on_retained_slots_transports_back566 parent s a b i wire checked all)).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
