import Yulang.BranchInputs
import Yulang.CommonNominalRecord

/-!
# Sharing the element of a sequence across captures (§6.5)

Each whole-sequence view associates a receiver class with an element
port. Several such classes can share one port, even when the classes
themselves stay distinct. Only whole views enter this relation. An
index read may propagate a value to a new union without identifying
the invariant ports of the two receivers.

The extractor supplies the views and the ports with known origins.
The check replays which origins have a distinct partner. The model
requires each view to describe the same normalized sequence type at a
given receiver. The result is conditional on that extraction, not on the
order of unifications or a choice of common tuple width.
-/
namespace Yulang.SequenceCenters

open SequenceSources (Edge Reached)
open SequenceBounds (seq seq_iff tuple tuple_subtype_iff)
open CommonNominalCarrier (Ty Equivalent subtype_refl subtype_trans pair record variant)
open CommonNominalEmbedding (embed)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

abbrev View := Nat × Nat

def links (views : List View) : List Edge :=
  views.flatMap fun p => (views.filter fun q => q.1 == p.1).map fun q => (p.2,q.2)

theorem link_iff (views : List View) (i j : Nat) :
    (i,j) ∈ links views ↔ ∃ r, (r,i) ∈ views ∧ (r,j) ∈ views := by
  simp only [links,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,u⟩,left,⟨s,v⟩,⟨right,eq⟩,a,b⟩
    change s = r at eq
    change u = i at a
    change v = j at b
    subst s u v
    exact ⟨_,left,right⟩
  · rintro ⟨r,left,right⟩
    exact ⟨_,left,_,⟨right,rfl⟩,rfl,rfl⟩

def Shared (views : List View) (origins : List Nat) (i : Nat) :=
  i ∈ origins ∧ ∃ j ∈ origins, j ≠ i ∧ Reached (links views) [i] j

def partner (edges : List Edge) (origins : List Nat) (i : Nat) : Bool :=
  match SequenceSources.scan edges (1 + edges.length) [i] [] with
  | none => false
  | some out => origins.any fun j => decide (j ≠ i ∧ j ∈ out)

theorem partner_iff (edges : List Edge) (origins : List Nat) (i : Nat) :
    partner edges origins i = true ↔ ∃ j ∈ origins, j ≠ i ∧ Reached edges [i] j := by
  obtain ⟨out,h,exactly⟩ := SequenceSources.complete edges [i]
  change SequenceSources.scan edges (1 + edges.length) [i] [] = some out at h
  simp only [partner,h,List.any_eq_true,decide_eq_true_eq,exactly]

def check (views : List View) (origins selected : List Nat) : Bool :=
  BranchInputs.same selected (origins.filter (partner (links views) origins))

theorem check_iff (views : List View) (origins selected : List Nat) :
    check views origins selected = true ↔ ∀ i, i ∈ selected ↔ Shared views origins i := by
  simp only [check,BranchInputs.same_iff,List.mem_filter,partner_iff,Shared]

def Model (name : Nat) (views : List View) (receiver element : Nat → Ty) :=
  ∀ r i, (r,i) ∈ views → Equivalent (receiver r) (seq name (element i))

variable {views : List View} {name i j : Nat} {origins selected : List Nat}
  {receiver element : Nat → Ty}

theorem same_view (ok : Model name views receiver element) (h : (i,j) ∈ links views) :
    Equivalent (element i) (element j) := by
  obtain ⟨r,left,right⟩ := (link_iff ..).mp h
  exact (seq_iff ..).mp (subtype_trans (ok r i left).2 (ok r j right).1)

theorem connected (ok : Model name views receiver element)
    (path : Reached (links views) [i] j) : Equivalent (element i) (element j) := by
  induction path with
  | start seed =>
    simp only [List.mem_singleton] at seed
    subst_vars
    exact ⟨subtype_refl _,subtype_refl _⟩
  | step _ edge ih =>
    have next := same_view ok edge
    exact ⟨subtype_trans ih.1 next.1,subtype_trans next.2 ih.2⟩

/-- The only restrictions on a proposed element assignment in this
fragment are equivalences along the incidence relation. -/
theorem model_iff (name : Nat) (views : List View) (element : Nat → Ty) :
    (∃ receiver, Model name views receiver element) ↔
    ∀ i j, (i,j) ∈ links views → Equivalent (element i) (element j) := by
  classical
  constructor
  · rintro ⟨_,ok⟩ _ _ edge
    exact same_view ok edge
  · intro h
    refine ⟨fun r => if p : ∃ i, (r,i) ∈ views then seq name (element p.choose) else .bottom, ?_⟩
    intro r i row
    have p : ∃ j, (r,j) ∈ views := ⟨i,row⟩
    have eq := h p.choose i ((link_iff ..).mpr ⟨r,p.choose_spec,row⟩)
    simp only [dite_eq_left p, Equivalent, seq_iff]
    exact ⟨⟨eq.1,eq.2⟩,⟨eq.2,eq.1⟩⟩

/-- Connectivity is also necessary for forced equality. Disconnected
components can hold an integer and a pair in a single model. -/
theorem forced_iff (name : Nat) (views : List View) (i j : Nat) :
    (∀ receiver element, Model name views receiver element → Equivalent (element i) (element j)) ↔
    Reached (links views) [i] j := by
  classical
  refine ⟨?_,fun path _ _ ok => connected ok path⟩
  intro forced
  apply Classical.byContradiction
  intro apart
  let int : Ty := .base .int
  let e (x : Nat) := if Reached (links views) [i] x then int else pair int int
  have supply : ∃ receiver, Model name views receiver e := by
    apply (model_iff ..).mpr
    intro a b edge
    obtain ⟨r,x,y⟩ := (link_iff ..).mp edge
    have rev := (link_iff views b a).mpr ⟨r,y,x⟩
    have sameSide : Reached (links views) [i] a ↔ Reached (links views) [i] b :=
      ⟨fun h => .step h edge, fun h => .step h rev⟩
    have eq : e a = e b := by simp only [e, sameSide]
    rw [eq]
    exact ⟨subtype_refl _, subtype_refl _⟩
  obtain ⟨r,ok⟩ := supply
  have le := (forced r e ok).1
  have self : Reached (links views) [i] i := .start (by simp)
  simp only [e, ite_eq_left self, ite_eq_right apart] at le
  exact BranchInputs.int_not_pair int int le

theorem selected_iff (cert : check views origins selected = true) (name i : Nat) :
    i ∈ selected ↔ i ∈ origins ∧ ∃ j ∈ origins, j ≠ i ∧
      ∀ receiver element, Model name views receiver element → Equivalent (element i) (element j) := by
  simp only [forced_iff, (check_iff ..).mp cert i, Shared]

theorem checked (cert : check views origins selected = true)
    (ok : Model name views receiver element) (hit : i ∈ selected) :
    ∃ j ∈ origins, j ≠ i ∧ Equivalent (element i) (element j) := by
  obtain ⟨_,j,mem,ne,path⟩ := ((check_iff ..).mp cert i).mp hit
  exact ⟨_,mem,ne,connected ok path⟩

/-- The two paths follow matching fields. Unselected siblings and record
tails need not be syntactically identical. Required fields here have
already been exposed at the front of their respective records. -/
inductive Aligned (a b : Ty) : Ty → Ty → Prop where
  | here : Aligned a b a b
  | left {x y} (l r : Ty) : Aligned a b x y → Aligned a b (pair x l) (pair y r)
  | right {x y} (l r : Ty) : Aligned a b x y → Aligned a b (pair l x) (pair r y)
  | field {x y} (n : Nat) (l r : Ty) :
      Aligned a b x y → Aligned a b (record n x l) (record n y r)
  | tag {x y} (n : Nat) : Aligned a b x y → Aligned a b (variant n x) (variant n y)
  | nested {x y} (n : Nat) : Aligned a b x y → Aligned a b (seq n x) (seq n y)

theorem Aligned.project {a b x y : Ty} (path : Aligned a b x y) (le : x ⊑ y) : a ⊑ b := by
  induction path with
  | here => exact le
  | left _ _ _ ih => exact ih ((CommonNominalCarrier.common_pair_iff ..).mp le).1
  | right _ _ _ ih => exact ih ((CommonNominalCarrier.common_pair_iff ..).mp le).2
  | field _ _ _ _ ih => exact ih ((CommonNominalCarrier.common_record_iff ..).mp le).1
  | tag _ _ ih => exact ih ((CommonNominalCarrier.common_variant_iff ..).mp le)
  | nested _ _ ih => exact ih ((seq_iff ..).mp le).1

theorem conflict (cert : check views origins selected = true)
    (left : i ∈ origins) (right : j ∈ origins) (shared : Reached (links views) [i] j)
    {xs ys : List Common.Ty} (different : xs.length ≠ ys.length)
    (fields : Aligned (embed (tuple xs)) (embed (tuple ys)) (element i) (element j)) :
    i ∈ selected ∧ ¬ Model name views receiver element := by
  have bad (le : element i ⊑ element j) : False :=
    different ((tuple_subtype_iff xs ys).mp
      ((CommonNominalConservativity.common_subtype_exact ..).mp (fields.project le))).1
  have ne : j ≠ i := by
    intro eq
    subst j
    exact bad (subtype_refl _)
  exact ⟨((check_iff ..).mp cert i).mpr ⟨left,j,right,ne,shared⟩,
    fun ok => bad (connected ok shared).1⟩

end Yulang.SequenceCenters
