import Fresh.ScriptRecordWidth

/-! The executable projection uses the receiver's port directly.
    The two extremal layouts are witnesses in the proof only. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
open Products
variable {κ : Type} [DecidableEq κ]

def Pick.possible : Pick → Bool
  | .absent => false
  | _ => true

def candidates (port : κ → Nat) : κ × Pick × Nat → List (Nat × Nat)
  | (_, .absent, _) => []
  | (_, .fixed i, j) => [(i,j)]
  | (k, .required, j) => [(port k,j)]
  | (k, .optional i, j) => [(port k,j),(i,j)]

def Plan.check (p : Plan κ) : Input κ → Bool
  | .known a => p.width a
  | .unknown _ => p.queries.all fun q => q.2.1.possible

def Plan.edges (p : Plan κ) : Input κ → List (Nat × Nat)
  | .known a => p.links a
  | .unknown f => p.queries.flatMap (candidates f)

variable (e : Form κ) (need : Products.Layout κ) (src : Input κ)

def check := (prepare e need).check src
def edges := (prepare e need).edges src

theorem size : (edges e need src).length ≤ 2 * need.length := by
  cases src with
  | known a =>
    rw [edges,Plan.edges,links]
    have le : (Products.links (e.layout a) need).length ≤ need.length :=
      List.length_filterMap_le _ _
    omega
  | unknown f =>
    induction need with
    | nil => simp [edges,Plan.edges,prepare]
    | cons a xs ih =>
      obtain ⟨k,j⟩ := a
      simp only [edges,Plan.edges,prepare,List.map_cons,List.flatMap_cons,List.length_append,
        List.length_cons] at *
      cases e.pick k <;> simp only [candidates,List.length_cons,List.length_nil] <;> omega

theorem possible (f : κ → Nat) (full : Bool) :
    check e need (.unknown f) = Products.accepts (e.layout (sample e need f full)) need := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Plan.check,prepare,List.all_eq_true,List.forall_mem_map,
    Products.accepts,Prod.forall]
  refine forall_congr' fun k => forall_congr' fun j => imp_congr_right fun mem => ?_
  rw [← Form.lookup,sample_lookup e need f full k j mem]
  cases e.pick k <;> cases full <;> rfl

theorem checked : check e need src = Samples.check e need src := by
  cases src with
  | known a => simp [check,Plan.check,Samples.check,bounds]
  | unknown f => simp [Samples.check,bounds,width,← possible]

theorem feasible : check e need src = true ↔ ∃ b, Allowed e need src b := by
  rw [checked,Samples.feasible]

private theorem alternatives (f : κ → Nat) (k : κ) (j i t : Nat) (mem : (k,j) ∈ need) :
    (i,t) ∈ candidates f (k,e.pick k,j) ↔
      (∃ full, field k (e.layout (sample e need f full)) = some i) ∧ j = t := by
  simp only [← Form.lookup,sample_lookup e need f _ k j mem]
  cases e.pick k <;> simp [candidates,Pick.select,Pick.requiredKey,eq_comm,← or_and_right,or_comm]

theorem selected (i j : Nat) :
    (i,j) ∈ edges e need src ↔ (i,j) ∈ Samples.edges e need src := by
  cases src with
  | known a => simp [edges,Plan.edges,Samples.edges,bounds]
  | unknown f =>
    rw [edges,Plan.edges,Samples.edges]
    simp only [List.mem_flatMap,links,Products.linked]
    constructor
    · rintro ⟨q,m,hit⟩
      obtain ⟨⟨k,t⟩,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨full,h⟩,rfl⟩ := (alternatives e need f k t i j mem).mp hit
      exact ⟨_,by cases full <;> simp [bounds],k,mem,h⟩
    · rintro ⟨b,m,k,mem,h⟩
      refine ⟨_,List.mem_map.mpr ⟨(k,j),mem,rfl⟩,(alternatives e need f k j i j mem).mpr
        ⟨?_,rfl⟩⟩
      simp [bounds] at m
      rcases m with rfl | rfl
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩

theorem routes (ok : check e need src = true) (i j : Nat) :
    (i,j) ∈ edges e need src ↔ ∃ b, Allowed e need src b ∧
      ∃ k, (k,j) ∈ need ∧ field k (e.layout b) = some i := by
  rw [selected,Samples.routes e need src ((checked e need src).symm.trans ok)]

end Fresh.Effect.ScriptRows.OpenRecord
