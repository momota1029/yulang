import Yulang.SequenceSources
import Yulang.SequenceUpdates

/-!
# Reopening weak tuple witnesses (§4.7, §4b.1, §6.5)

An indexed replacement supplies a value. Its enclosing record key
alone cannot require other values at that key to have the same tuple
width. A demand on the tuple itself is different. We check this
distinction on the finite graph of a capture, with separate edges
for product fields, option payloads, list elements and other children.

The extractor supplies the constructor origins, annotation boundaries,
shared roots and demands. Type statements below concern one selected
positive path and a valid sequence of replacements. At a list boundary
they concern the selected element, without dropping any invariant
upper bound from the surrounding program.
-/
namespace Yulang.WeakProducts

open SequenceSources (Edge Reached scan complete)

structure View where
  roots : List Nat
  constructed : List Nat
  barriers : List Nat
  fields : List Edge
  payloads : List Edge
  elements : List Edge
  other : List Edge
  tuples : List Nat
  required : List Nat

namespace View

variable (v : View)

def children := v.fields ++ v.payloads ++ v.elements

/-- All shared coordinates, including arguments and results of arrows.
Traversing such an arrow alone cannot establish a construction witness. -/
def Visible := Reached (v.children ++ v.other) v.roots

inductive Supplied : Nat → Prop where
  | root {i} : i ∈ v.roots → i ∈ v.constructed → i ∉ v.barriers → Supplied i
  | field {i j} : Supplied i → (i,j) ∈ v.fields → j ∉ v.barriers → Supplied j
  | payload {i j} : Supplied i → (i,j) ∈ v.payloads → j ∉ v.barriers → Supplied j
  | element {i j} : Supplied i → (i,j) ∈ v.elements → j ∉ v.barriers → Supplied j

/-- A direct construction origin is local evidence. An inherited one
requires an uninterrupted path from a constructed shared root. -/
def Witness (i : Nat) :=
  v.Visible i ∧ i ∈ v.tuples ∧ i ∉ v.required ∧ (i ∈ v.constructed ∨ v.Supplied i)

def seeds := v.roots.filter fun i => i ∈ v.constructed ∧ i ∉ v.barriers
def edges := v.children.filter fun e => e.2 ∉ v.barriers

theorem supplied_iff (i : Nat) : v.Supplied i ↔ Reached v.edges v.seeds i := by
  constructor
  · intro h
    induction h with
    | root r c b => exact .start (by simp [seeds,r,c,b])
    | field _ e b ih => exact .step ih (by simp [edges,children,e,b])
    | payload _ e b ih => exact .step ih (by simp [edges,children,e,b])
    | element _ e b ih => exact .step ih (by simp [edges,children,e,b])
  · intro h
    induction h with
    | start p =>
      simp only [seeds,List.mem_filter,decide_eq_true_eq] at p
      exact .root p.1 p.2.1 p.2.2
    | step _ e ih =>
      simp only [edges,children,List.mem_filter,decide_eq_true_eq,List.mem_append] at e
      rcases e with ⟨(f | p) | l, b⟩
      · exact .field ih f b
      · exact .payload ih p b
      · exact .element ih l b

theorem supplied_visible {i : Nat} (h : v.Supplied i) : v.Visible i := by
  induction h with
  | root r _ _ => exact .start r
  | field _ e _ ih => exact .step ih (by simp [children,e])
  | payload _ e _ ih => exact .step ih (by simp [children,e])
  | element _ e _ ih => exact .step ih (by simp [children,e])

theorem witness_key {i j : Nat} (h : v.Supplied i) (field : (i,j) ∈ v.fields)
    (free : j ∉ v.barriers) (pair : j ∈ v.tuples) (unread : j ∉ v.required) :
    v.Witness j :=
  let w := Supplied.field h field free
  ⟨v.supplied_visible w, pair, unread, .inr w⟩

end View

def walk (es : List Edge) (rs : List Nat) :=
  (scan es (rs.length + es.length) rs []).getD []

theorem walk_iff (es : List Edge) (rs : List Nat) (i : Nat) :
    i ∈ walk es rs ↔ Reached es rs i := by
  obtain ⟨_, h, exactSet⟩ := complete es rs
  rw [walk, h]
  exact exactSet i

def check (v : View) (selected : List Nat) : Bool :=
  let seen := walk (v.children ++ v.other) v.roots
  let supplied := walk v.edges v.seeds
  let want := seen.filter fun i =>
    i ∈ v.tuples ∧ i ∉ v.required ∧ (i ∈ v.constructed ∨ i ∈ supplied)
  want.all selected.contains && selected.all want.contains

theorem check_iff (v : View) (selected : List Nat) :
    check v selected = true ↔ ∀ i, i ∈ selected ↔ v.Witness i := by
  simp only [check, Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.mem_filter,decide_eq_true_eq,walk_iff,View.Witness,View.Visible,View.supplied_iff]
  exact ⟨fun ⟨lhs,rhs⟩ i => ⟨rhs i,lhs i⟩,
    fun h => ⟨fun i => (h i).mpr,fun i => (h i).mp⟩⟩

open SequenceUpdates (snapshots inputs Valid visible_iff)
open SequenceBounds (Frame wrap wrap_iff tuple tuple_subtype_iff)
open CommonNominalCarrier (Ty subtype_refl subtype_trans)
open CommonNominalTypeFlow (joinTypes join_types_below)
open CommonNominalTypeBounds (meetTypes below_meet_types)
open CommonNominalEmbedding (embed)

local infix:50 " ⊑ " => CommonNominalCarrier.Subtype
abbrev Fields := List Common.Ty
def value (xs : Fields) := embed (tuple xs)

/-- One selected position in a sequence. Every snapshot must fit.
A site marked as a shape demand would additionally require some
tuple of the replacement's width above the shared element type.
Actual upper bounds (including declared types) remain in force. -/
def Admits (release : Nat → Prop) (i : Nat) (fs : List Frame) (xs : List Fields)
    (edits : List (Nat × Fields)) (uses : List Ty) (a : Ty) : Prop :=
  (∀ ys ∈ snapshots xs edits, ∀ row ∈ ys, wrap fs (value row) ⊑ wrap fs a) ∧
  (∀ u ∈ uses, wrap fs a ⊑ wrap fs u) ∧
  (¬ release i → ∀ e ∈ edits, ∃ bs : Fields,
    bs.length = e.2.length ∧ wrap fs a ⊑ wrap fs (value bs))

variable {release : Nat → Prop} {i : Nat} {fs : List Frame}
  {xs : List Fields} {edits : List (Nat × Fields)} {uses : List Ty} {a : Ty}

theorem bounds_iff (valid : Valid xs edits) :
    Admits release i fs xs edits uses a ↔
      (joinTypes ((inputs xs edits).map value) ⊑ a ∧ a ⊑ meetTypes uses) ∧
      (¬ release i → ∀ e ∈ edits, ∃ bs : Fields,
        bs.length = e.2.length ∧ a ⊑ value bs) := by
  simp only [Admits,wrap_iff,join_types_below,below_meet_types,List.forall_mem_map,and_assoc]
  apply and_congr_left
  intro _
  constructor
  · intro h row mem
    obtain ⟨ys,hy,inRow⟩ := (visible_iff xs edits valid row).mpr mem
    exact h ys hy row inRow
  · intro h ys hy row inRow
    exact h row ((visible_iff xs edits valid row).mp ⟨ys,hy,inRow⟩)

/-- For a witness site the join of *all* supplied values is the least
solution if there is any solution. Writes need not have distinct indices. -/
theorem interval_iff (valid : Valid xs edits) (free : release i) :
    (∃ a, Admits release i fs xs edits uses a) ↔
      joinTypes ((inputs xs edits).map value) ⊑ meetTypes uses := by
  constructor
  · rintro ⟨a, ok⟩
    obtain ⟨⟨lo,hi⟩,_⟩ := (bounds_iff valid).mp ok
    exact subtype_trans lo hi
  · intro h
    exact ⟨_, (bounds_iff valid).mpr ⟨⟨subtype_refl _,h⟩, fun no => (no free).elim⟩⟩

theorem least (valid : Valid xs edits) (free : release i)
    (ok : Admits release i fs xs edits uses a) :
    let lo := joinTypes ((inputs xs edits).map value)
    Admits release i fs xs edits uses lo ∧ lo ⊑ a := by
  obtain ⟨⟨lo,hi⟩,_⟩ := (bounds_iff valid).mp ok
  exact ⟨(bounds_iff valid).mpr ⟨⟨subtype_refl _,subtype_trans lo hi⟩,
      fun no => (no free).elim⟩,lo⟩

/-- One disagreeing width rules out treating the replacement as a
shape demand, even when no earlier value survives in the final array. -/
theorem necessary (valid : Valid xs edits) (ok : Admits release i fs xs edits uses a)
    {row : Fields} (old : row ∈ inputs xs edits) {e : Nat × Fields} (put : e ∈ edits)
    (diff : row.length ≠ e.2.length) : release i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨⟨lo,_⟩, demands⟩ := (bounds_iff valid).mp ok
  obtain ⟨bs, size, hi⟩ := demands no e put
  have le := (join_types_below ..).mp lo _ (List.mem_map.mpr ⟨row,old,rfl⟩)
  have cmp := (CommonNominalConservativity.common_subtype_exact ..).mp (subtype_trans le hi)
  exact diff (((tuple_subtype_iff row bs).mp cmp).1.trans size)

/-- A two-row experiment distinguishes the two policies at every
coordinate. The replacement overwrites the sole original tuple. -/
theorem replace_iff (release : Nat → Prop) (i : Nat) (fs : List Frame)
    (x y : Fields) (diff : x.length ≠ y.length) :
    (∃ a, Admits release i fs [x] [(0,y)] [] a) ↔ release i := by
  have valid : Valid [x] [(0,y)] := by simp [Valid]
  constructor
  · rintro ⟨_,ok⟩
    exact necessary valid ok (row := x) (by simp [inputs]) (e := (0,y)) (by simp) diff
  · intro h
    apply (interval_iff valid h).mpr
    simp [below_meet_types]

/-- A witness report is correct exactly when the two procedures
agree on the existence of solutions for all typed experiments. A missing or extra site changes the admissibility
of at least one valid update. This quantifies over freely chosen probes
on the reported coordinates, not over programs realizing those probes. -/
theorem experiments_iff (v : View) (selected : List Nat) :
    check v selected = true ↔
    ∀ i fs xs edits uses, Valid xs edits →
      ((∃ a, Admits (· ∈ selected) i fs xs edits uses a) ↔
        ∃ a, Admits v.Witness i fs xs edits uses a) := by
  constructor
  · intro cert i fs xs edits uses _
    simp only [Admits,(check_iff v selected).mp cert i]
  · intro all
    apply (check_iff v selected).mpr
    intro i
    let n : Common.Ty := .base .int
    have diff : [n,n].length ≠ [n,n,n].length := by decide
    have valid : Valid [[n,n]] [(0,[n,n,n])] := by simp [Valid]
    exact (replace_iff _ i [] _ _ diff).symm.trans
      ((all i [] _ _ [] valid).trans (replace_iff _ i [] _ _ diff))

/-- A declared demand for the old width is enforced even at a site
where the replacement contributes no width demand of its own. -/
theorem pinned (valid : Valid xs edits) {row required : Fields}
    (new : row ∈ inputs xs edits) (fixed : value required ∈ uses)
    (diff : row.length ≠ required.length) :
    ¬ ∃ a, Admits release i fs xs edits uses a := by
  rintro ⟨_,ok⟩
  obtain ⟨⟨lo,hi⟩,_⟩ := (bounds_iff valid).mp ok
  have le := (join_types_below ..).mp lo _ (List.mem_map.mpr ⟨row,new,rfl⟩)
  have bound := (below_meet_types ..).mp hi _ fixed
  have cmp := (CommonNominalConservativity.common_subtype_exact ..).mp (subtype_trans le bound)
  exact diff ((tuple_subtype_iff row required).mp cmp).1

/-- Regression at a record key. The old tuple is overwritten. The same
report allows the change in a free slot and rejects it at a fixed one. -/
theorem checked_field {v : View} {selected : List Nat} (cert : check v selected = true)
    {parent field : Nat} (h : v.Supplied parent) (edge : (parent,field) ∈ v.fields)
    (free : field ∉ v.barriers) (pair : field ∈ v.tuples) (unread : field ∉ v.required)
    (label : Nat) (tail : Ty) (x y : Fields) (diff : x.length ≠ y.length) :
    let fits := Admits (· ∈ selected) field [.field label tail] [x] [(0,y)]
    (∃ a, fits [] a) ∧ ¬ ∃ a, fits [value x] a := by
  have p := ((check_iff ..).mp cert _).mpr (v.witness_key h edge free pair unread)
  exact ⟨(replace_iff _ _ _ _ _ diff).mpr p,
    pinned (by simp [Valid]) (row := y) (by simp [inputs]) (required := x) (by simp) diff.symm⟩

end Yulang.WeakProducts
