import Yulang.SequenceSources

/-!
# Independent inputs of a branch (§4.7b)

The edge list here runs from suppliers to consumers. A demand travels
backwards and marks every argument that can affect it. From the remaining
arguments, propagate forwards. This is a check of the two resulting sets,
not a bound on the number of times the graph can be revisited.

For the value-flow fragment below, we prove that adding an arbitrary new
type at all still-free arguments has a least extension of *any* solution.
Only the marked ports need to change. Products, effect rows, invariant
sequence centers and field selection are resolved outside this fragment.
The caller supplies the representative graph and the demand roots.
-/
namespace Yulang.BranchInputs

open SequenceSources (Edge Reached)
open CommonNominalCarrier (Ty subtype_refl subtype_trans common_union_is_join)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

def reverseEdges (edges : List Edge) := edges.map Prod.swap

def same [BEq α] (l r : List α) :=
  l.all r.contains && r.all l.contains

theorem same_iff [BEq α] [LawfulBEq α] (l r : List α) :
    same l r = true ↔ ∀ x, x ∈ l ↔ x ∈ r := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨a,b⟩ x => ⟨a x,b x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

def reach (edges : List Edge) (roots seen : List Nat) : Bool :=
  match SequenceSources.scan edges (roots.length + edges.length) roots [] with
  | none => false
  | some out => same seen out

theorem reach_iff (edges : List Edge) (roots seen : List Nat) :
    reach edges roots seen = true ↔ ∀ i, i ∈ seen ↔ Reached edges roots i := by
  obtain ⟨out,h,exactly⟩ := SequenceSources.complete edges roots
  simp only [reach, h, same_iff, exactly]

structure Report where
  edges : List Edge
  inputs : List Nat
  needs : List Nat
  blocked : List Nat
  marked : List Nat
  products : List Edge
  deferred : List Edge

def Report.free (r : Report) := r.inputs.filter (fun i => i ∉ r.blocked)

/-- Only include candidates for which no other separation rule applies.
A deferred edge is retained as a directed lower bound. -/
def check (r : Report) : Bool :=
  reach (reverseEdges r.edges) r.needs r.blocked &&
    reach r.edges r.free r.marked &&
    r.products.all r.edges.contains &&
    same r.deferred (r.products.filter fun e => decide (e.2 ∈ r.marked ∧ e.2 ∉ r.blocked))

def Checked (r : Report) :=
  (∀ i, i ∈ r.blocked ↔ Reached (reverseEdges r.edges) r.needs i) ∧
  (∀ i, i ∈ r.marked ↔ Reached r.edges r.free i) ∧
  (∀ e ∈ r.products, e ∈ r.edges) ∧
  ∀ e, e ∈ r.deferred ↔ e ∈ r.products ∧ e.2 ∈ r.marked ∧ e.2 ∉ r.blocked

theorem check_iff (r : Report) : check r = true ↔ Checked r := by
  simp only [check, Checked, Bool.and_eq_true, reach_iff, same_iff, List.mem_filter,
    List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq, and_assoc]

variable {r : Report} {i j : Nat}

theorem free_iff (cert : check r = true) (i : Nat) :
    i ∈ r.free ↔ i ∈ r.inputs ∧ ¬ Reached (reverseEdges r.edges) r.needs i := by
  simp only [Report.free, List.mem_filter, decide_eq_true_eq, ((check_iff r).mp cert).1]

theorem disjoint (cert : check r = true) (h : i ∈ r.marked) : i ∉ r.blocked := by
  obtain ⟨back,forward,_⟩ := (check_iff r).mp cert
  have seen := (forward i).mp h
  clear h
  induction seen with
  | start seed => exact fun bad => ((free_iff cert _).mp seed).2 ((back _).mp bad)
  | step _ edge ih =>
    exact fun bad => ih ((back _).mpr (.step ((back _).mp bad)
      (List.mem_map.mpr ⟨_,edge,rfl⟩)))

theorem deferred_iff (cert : check r = true) (e : Edge) :
    e ∈ r.deferred ↔ e ∈ r.products ∧ Reached r.edges r.free e.2 := by
  obtain ⟨_,forward,_,selected⟩ := (check_iff r).mp cert
  rw [selected, ← forward]
  exact ⟨fun ⟨p,m,_⟩ => ⟨p,m⟩,fun ⟨p,m⟩ => ⟨p,m,disjoint cert m⟩⟩

theorem keep (cert : check r = true) (needed : Reached (reverseEdges r.edges) r.needs j) :
    (i,j) ∉ r.deferred := by
  have ok := (check_iff r).mp cert
  exact fun h => ((ok.2.2.2 _).mp h).2.2 ((ok.1 j).mpr needed)

structure Models (r : Report) (upper values : Nat → Ty) : Prop where
  flow : ∀ i j, (i,j) ∈ r.edges → values i ⊑ values j
  use : ∀ i ∈ r.needs, values i ⊑ upper i

variable {upper values : Nat → Ty}

theorem demanded (cert : check r = true) (ok : Models r upper values)
    (hit : i ∈ r.blocked) : ∃ j ∈ r.needs, values i ⊑ upper j := by
  have seen := (((check_iff r).mp cert).1 i).mp hit
  clear hit
  induction seen with
  | start seed => exact ⟨_,seed,ok.use _ seed⟩
  | step _ edge ih =>
    obtain ⟨j,h,g⟩ := ih
    obtain ⟨⟨x,y⟩,e,eq⟩ := List.mem_map.mp edge
    cases eq
    exact ⟨j,h,subtype_trans (ok.flow x y e) g⟩

def extend (r : Report) (values : Nat → Ty) (extra : Ty) (i : Nat) : Ty :=
  if i ∈ r.marked then .union (values i) extra else values i

def Extension (r : Report) (upper values : Nat → Ty) (extra : Ty) (next : Nat → Ty) :=
  Models r upper next ∧ (∀ i, values i ⊑ next i) ∧ ∀ i ∈ r.free, extra ⊑ next i

theorem contains (r : Report) (values : Nat → Ty) (extra : Ty) (i : Nat) :
    values i ⊑ extend r values extra i ∧ (i ∈ r.marked → extra ⊑ extend r values extra i) := by
  unfold extend
  split
  · obtain ⟨a,b⟩ := (common_union_is_join (values i) extra _).mp (subtype_refl _)
    exact ⟨a,fun _ => b⟩
  · exact ⟨subtype_refl _, fun h => absurd h (by assumption)⟩

theorem extension (cert : check r = true) (ok : Models r upper values) (extra : Ty) :
    Extension r upper values extra (extend r values extra) := by
  obtain ⟨back,forward,_⟩ := (check_iff r).mp cert
  have h := contains r values extra
  refine ⟨⟨?_,?_⟩,fun i => (h i).1,fun i mem => (h i).2 ((forward i).mpr (.start mem))⟩
  · intro i j edge
    have old := subtype_trans (ok.flow _ _ edge) (h j).1
    by_cases hit : i ∈ r.marked
    · have next := (forward j).mpr (.step ((forward i).mp hit) edge)
      rw [extend,ite_eq_left hit,common_union_is_join]
      exact ⟨old,(h j).2 next⟩
    · rw [extend,ite_eq_right hit]
      exact old
  · intro i need
    have miss : i ∉ r.marked := fun hit => disjoint cert hit ((back i).mpr (.start need))
    rw [extend,ite_eq_right miss]
    exact ok.use i need

theorem least (cert : check r = true) (ok : Models r upper values) (extra : Ty) :
    Extension r upper values extra (extend r values extra) ∧
    ∀ next, Extension r upper values extra next → ∀ i, extend r values extra i ⊑ next i := by
  refine ⟨extension cert ok extra,?_⟩
  rintro next ⟨model,old,added⟩ i
  by_cases hit : i ∈ r.marked
  · rw [extend,ite_eq_left hit,common_union_is_join]
    refine ⟨old i,?_⟩
    have seen := (((check_iff r).mp cert).2.1 i).mp hit
    clear hit
    induction seen with
    | start h => exact added _ h
    | step _ edge ih => exact subtype_trans ih (model.flow _ _ edge)
  · rw [extend,ite_eq_right hit]
    exact old i

/-- A product lower bound at the join does not force the argument
to have that product shape. An extra type that violates a proposed
upper bound at the join supplies a countermodel. -/
theorem independent (cert : check r = true) (ok : Models r upper values)
    (cut : (i,j) ∈ r.deferred) (extra limit : Ty) (conflict : ¬ extra ⊑ limit) :
    ∃ next, Extension r upper values extra next ∧
      (∀ k ∈ r.blocked, next k = values k) ∧ ¬ next j ⊑ limit := by
  have hit : j ∈ r.marked := ((((check_iff r).mp cert).2.2.2 _).mp cut).2.1
  refine ⟨_,extension cert ok extra,?_,fun le =>
    conflict (subtype_trans ((contains r values extra j).2 hit) le)⟩
  intro k blocked
  have miss : k ∉ r.marked := fun marked => disjoint cert marked blocked
  exact ite_eq_right miss

theorem int_not_pair (a b : Ty) : ¬ (.base .int : Ty) ⊑ CommonNominalCarrier.pair a b := by
  intro h
  let env : CommonNominalFinite.Environment Common.Row := ⟨fun _ => .bottom, fun _ => []⟩
  exact (CommonNominalFinite.producerLe_iff_probe _ _).mp (h 0) 0 env (.pairFirst .trivial) True.intro

/-- The deferred product still contributes to the result, even in an
extension that can be shown to fall outside every pair demand. -/
theorem int_branch (cert : check r = true) (ok : Models r upper values)
    (cut : (i,j) ∈ r.deferred) :
    ∃ next, Extension r upper values (.base .int) next ∧
      values i ⊑ next j ∧ (.base .int : Ty) ⊑ next j ∧
      ∀ a b, ¬ next j ⊑ CommonNominalCarrier.pair a b := by
  obtain ⟨_,_,edges,choice⟩ := (check_iff r).mp cert
  obtain ⟨candidate,hit,_⟩ := (choice _).mp cut
  have sub := (contains r values (.base .int) j).2 hit
  have step := extension cert ok (.base .int)
  exact ⟨_,step,subtype_trans (step.2.1 i) (step.1.flow i j (edges _ candidate)),
    sub,fun a b limit => int_not_pair a b (subtype_trans sub limit)⟩

end Yulang.BranchInputs
