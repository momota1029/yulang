import Yulang.SequenceBounds

/-!
# A shared element type across indexed replacements

§4b.1, §6.5. The observation is made at every prefix, including the empty
prefix. A later write can overwrite a value before the last observation.
Indices are arbitrary natural numbers with a separate validity premise.

The two selectors describe a single slot of interest. One picks complete
stored sequences and one picks elements produced by built-in reads. Either
can skip values belonging to a different alternative. We reason about a
supplied selection, without computing it from the surface syntax.
-/
namespace Yulang.SequenceUpdates

open SequenceBounds (Frame Source Fits Whole Indexed lower upper)
open CommonNominalCarrier (Ty)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

variable {α : Type}

def snapshots : List α → List (Nat × α) → List (List α)
  | xs, [] => [xs]
  | xs, (i,v) :: rest => xs :: snapshots (xs.set i v) rest

def inputs (xs : List α) (edits : List (Nat × α)) := xs ++ edits.map Prod.snd

def Valid (xs : List α) (edits : List (Nat × α)) := ∀ e ∈ edits, e.1 < xs.length

theorem initial (xs : List α) (edits : List (Nat × α)) : xs ∈ snapshots xs edits := by
  cases edits <;> simp [snapshots]

/-- Exactly the supplied values occur in the snapshots. This also covers
repeated writes to the same index, including an immediate overwrite. -/
theorem visible_iff (xs : List α) (edits : List (Nat × α)) (ok : Valid xs edits)
    (v : α) : (∃ ys ∈ snapshots xs edits, v ∈ ys) ↔ v ∈ inputs xs edits := by
  induction edits generalizing xs with
  | nil => simp [inputs, snapshots]
  | cons e rest ih =>
    obtain ⟨i,w⟩ := e
    have valid : i < xs.length := ok (i,w) (by simp)
    have later : Valid (xs.set i w) rest := by
      intro e he
      simpa using ok e (List.mem_cons_of_mem _ he)
    simp only [snapshots, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [ih _ later]
    simp only [inputs, List.map_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (inOld | inNew | inRest)
      · exact .inl inOld
      · rcases List.mem_or_eq_of_mem_set inNew with old | eq
        · exact .inl old
        · exact .inr (.inl eq)
      · exact .inr (.inr inRest)
    · rintro (inOld | rfl | inRest)
      · exact .inl inOld
      · exact .inr (.inl (List.mem_set valid _))
      · exact .inr (.inr inRest)

/-- Both declarations and reads are selected before merging. -/
theorem selected_iff {β : Type} (pick : α → Option β) (xs : List α)
    (edits : List (Nat × α)) (ok : Valid xs edits) (p : β → Prop) :
    (∀ ys ∈ snapshots xs edits, ∀ s ∈ ys.filterMap pick, p s) ↔
    ∀ s ∈ (inputs xs edits).filterMap pick, p s := by
  constructor
  · intro h s hs
    obtain ⟨v,hv,r⟩ := List.mem_filterMap.mp hs
    obtain ⟨ys,hy,mem⟩ := (visible_iff xs edits ok v).mpr hv
    exact h ys hy s (List.mem_filterMap.mpr ⟨v,mem,r⟩)
  · intro h ys hy s hs
    obtain ⟨v,hv,r⟩ := List.mem_filterMap.mp hs
    exact h s (List.mem_filterMap.mpr ⟨v,(visible_iff xs edits ok v).mp ⟨ys,hy,hv⟩,r⟩)

open CommonBoundCoalescing in
/-- The single-replacement result of ArrayVariance for any finite trace. -/
theorem indexed_writes_iff (xs : List Common.Ty) (edits : List (Nat × Common.Ty))
    (ok : Valid xs edits) (a : Common.Ty) :
    (∀ ys ∈ snapshots xs edits, Common.Subtype (joinTypes ys) a) ↔
    Common.Subtype (joinTypes (inputs xs edits)) a := by
  simp only [joinTypes_le_iff]
  constructor
  · intro h v hv
    obtain ⟨ys,hy,mem⟩ := (visible_iff xs edits ok v).mpr hv
    exact h ys hy v mem
  · intro h ys hy v hv
    exact h v ((visible_iff xs edits ok v).mp ⟨ys,hy,hv⟩)

variable (name : Nat) (fs : List Frame) (whole read : α → Option Source)
  (xs : List α) (edits : List (Nat × α)) (uses : List Ty)

def Shared (a : Ty) :=
  ∀ ys ∈ snapshots xs edits, Fits name fs (ys.filterMap whole) (ys.filterMap read) uses a

theorem shared_iff (ok : Valid xs edits) (a : Ty) :
    Shared name fs whole read xs edits uses a ↔
    Fits name fs ((inputs xs edits).filterMap whole) ((inputs xs edits).filterMap read) uses a := by
  have f := selected_iff whole xs edits ok (fun s => Whole name fs s .list a)
  have r := selected_iff read xs edits ok (fun s => Indexed name fs s a)
  constructor
  · intro h
    exact ⟨f.mp (fun ys hy => (h ys hy).1), r.mp (fun ys hy => (h ys hy).2.1),
      (h xs (initial xs edits)).2.2⟩
  · intro h ys hy
    exact ⟨f.mpr h.1 ys hy, r.mpr h.2.1 ys hy, h.2.2⟩

/-- A single interval is necessary and sufficient for one type shared
by every snapshot. The quantifier on the type precedes every observation. -/
theorem interval_iff (ok : Valid xs edits) :
    (∃ a, Shared name fs whole read xs edits uses a) ↔
    let fixed := (inputs xs edits).filterMap whole
    let reads := (inputs xs edits).filterMap read
    lower fixed reads ⊑ upper fixed uses := by
  simp only [shared_iff name fs whole read xs edits uses ok]
  exact SequenceBounds.interval_iff ..

/-- For a nonempty array, validity admits at least one schedule for every
list of replacement values. Requiring the same type for all valid choices
of indices imposes exactly the same constraints as listing those values. -/
theorem all_indices_iff (nonempty : 0 < xs.length) (values : List α) (a : Ty) :
    (∀ steps : List (Nat × α), Valid xs steps → steps.map Prod.snd = values →
      Shared name fs whole read xs steps uses a) ↔
    Fits name fs ((xs ++ values).filterMap whole) ((xs ++ values).filterMap read) uses a := by
  constructor
  · intro h
    let steps := values.map (fun v => (0,v))
    have valid : Valid xs steps := by
      intro e he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
      exact nonempty
    have eq : steps.map Prod.snd = values := by simp [steps,Function.comp_def]
    have fit := (shared_iff name fs whole read xs steps uses valid a).mp (h steps valid eq)
    simpa only [inputs,eq] using fit
  · intro h steps valid eq
    apply (shared_iff name fs whole read xs steps uses valid a).mpr
    simpa only [inputs,eq] using h

/-- Unrelated alternatives, earlier and later writes, and extra upper
bounds cannot hide a conflict between two complete sequences. -/
theorem fixed_conflict (ok : Valid xs edits) (x y : Source)
    (hx : x ∈ (inputs xs edits).filterMap whole)
    (hy : y ∈ (inputs xs edits).filterMap whole)
    (conflict : ¬ CommonNominalCarrier.Equivalent x.2 y.2) :
    ¬ ∃ a, Shared name fs whole read xs edits uses a := by
  rintro ⟨a,h⟩
  have f := (shared_iff name fs whole read xs edits uses ok a).mp h
  apply conflict
  apply (SequenceBounds.fixed_pair_iff name fs x y).mp
  exact ⟨a, by simpa using And.intro (f.1 x hx) (f.1 y hy),
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

/-- The middle value is overwritten before the last snapshot. Both
endpoints are compatible even when no single element type covers the run.
Here none marks an unrelated alternative in the outer element. -/
theorem overwritten_iff (x y : Source) :
    (∃ a, Shared name fs id (fun _ => none) [some x, none]
      [(0, some y), (0, some x)] [] a) ↔ CommonNominalCarrier.Equivalent x.2 y.2 := by
  have ok : Valid [some x, none] [(0, some y), (0, some x)] := by
    simp [Valid]
  rw [← SequenceBounds.fixed_pair_iff name fs x y]
  simp only [shared_iff _ _ _ _ _ _ _ ok]
  simp [Fits, inputs]
  exact ⟨fun ⟨a,h,k,_⟩ => ⟨a,h,k⟩, fun ⟨a,h,k⟩ => ⟨a,h,k,h⟩⟩

/-- In particular, restoring a pair-valued list cannot make a transient
triple-valued list a legal replacement, even beneath selected wrappers. -/
theorem overwritten_arities (s t : ArrayVariance.Kind) (as bs : List Common.Ty)
    (different : as.length ≠ bs.length) :
    let x := SequenceBounds.productSource s as
    let y := SequenceBounds.productSource t bs
    ¬ ∃ a, Shared name fs id (fun _ => none) [some x, none]
      [(0, some y), (0, some x)] [] a := by
  intro x y h
  exact (SequenceBounds.different_arities name fs s t as bs different).1
    ((SequenceBounds.fixed_pair_iff name fs x y).mpr ((overwritten_iff name fs x y).mp h))

end Yulang.SequenceUpdates
