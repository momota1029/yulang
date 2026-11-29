import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeDemand320 (Demand)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias alias_mono)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)
open GeneralDeclarativeGraphRows321 (shapeOf structural observed)
open GeneralDeclarativeK2Graph321 (Shape Descends Path path_cat)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativePriority321 (RootRecurs)
open FiniteClosure496 (Graph Walk Contained)

/-- A computational wrapper for reusing alias lookup on the unfiltered
original state. It is never an authority table for readiness. -/
def allRawRows496 (s : State) : Table := ⟨s.equations,[],[]⟩

def allRawRowsAttached496 (s : State) : Attached s (allRawRows496 s) :=
  ⟨fun _ h => h,by simp [allRawRows496]⟩

def rawAliasGraph496 (s : State) : Graph := projectedAliasGraph496 s (allRawRows496 s)

theorem raw_alias_graph_exact496 (s : State) (a b : Nat) :
    rawAliasGraph496 s a b = true ↔ Alias s a b := by
  have att := allRawRowsAttached496 s
  have exactRows : ∀ row, row ∈ (restriction (support att)).equations ↔ row ∈ s.equations := by
    intro row
    rw [visible_iff att]
    simp [allRawRows496,visible]
  rw [rawAliasGraph496,projected_alias_graph_exact496 att]
  exact ⟨alias_mono (s := restriction (support att)) (t := s) rfl (fun row h => (exactRows row).mp h),
    alias_mono (s := s) (t := restriction (support att)) rfl (fun row h => (exactRows row).mpr h)⟩

def rawShapeChildren496 (row : Equation) : List Nat :=
  (shapeOf row.right).elim [] Shape.children

theorem raw_shape_child_exact496 (e : Equation) (b : Nat) :
    b ∈ rawShapeChildren496 e ↔ ∃ shape, shapeOf e.right = some shape ∧ b ∈ shape.children := by
  cases h : shapeOf e.right <;> simp [rawShapeChildren496,h]

def rawStructuralPool496 (s : State) (site : Nat) : List Nat :=
  site :: s.equations.flatMap rawShapeChildren496

def initialRawStructuralGraph496 (s : State) (site : Nat) : Graph :=
  let known := rawAliasGraph496 s
  let pool := rawStructuralPool496 s site
  fun a b => pool.contains a &&
    s.equations.any (fun row => known a row.left && (rawShapeChildren496 row).contains b)

theorem initial_raw_structural_graph_exact496 (s : State) (site a b : Nat) :
    initialRawStructuralGraph496 s site a b = true ↔
      a ∈ rawStructuralPool496 s site ∧ Descends (structural s) a b := by
  unfold initialRawStructuralGraph496
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true,raw_alias_graph_exact496,
    raw_shape_child_exact496]
  constructor
  · rintro ⟨inPool,⟨row,h,alias,shape,decoded,child⟩⟩
    exact ⟨inPool,shape,⟨row.left,alias,row.right,by cases row; exact h,decoded⟩,child⟩
  · rintro ⟨inPool,shape,⟨owner,alias,exp,present,decoded⟩,child⟩
    exact ⟨inPool,⟨⟨owner,exp⟩,present,alias,shape,decoded,child⟩⟩

theorem raw_descendant_is_in_pool496 {s : State} {site a b : Nat}
    (step : Descends (structural s) a b) : b ∈ rawStructuralPool496 s site := by
  obtain ⟨shape,⟨owner,_,exp,seen,decoded⟩,child⟩ := step
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨⟨owner,exp⟩,seen,
    (raw_shape_child_exact496 _ _).mpr ⟨shape,decoded,child⟩⟩)

theorem raw_structural_graph_contained496 (s : State) (site : Nat) :
    Contained (initialRawStructuralGraph496 s site) (rawStructuralPool496 s site) := by
  intro a b seen
  obtain ⟨aIn,step⟩ := (initial_raw_structural_graph_exact496 s site a b).mp seen
  exact ⟨aIn,raw_descendant_is_in_pool496 step⟩

theorem raw_nonempty_walk_exact496 (s : State) (site a b : Nat)
    (aIn : a ∈ rawStructuralPool496 s site) :
    Walk (initialRawStructuralGraph496 s site) a b ↔
      ∃ first, Descends (structural s) a first ∧ Path (structural s) first b := by
  constructor
  · intro walk
    clear aIn
    induction walk with
    | step seen =>
      exact ⟨_,((initial_raw_structural_graph_exact496 s site _ _).mp seen).2,.refl _⟩
    | along _ _ left right =>
      obtain ⟨_,first,middle⟩ := left
      obtain ⟨_,next,rest⟩ := right
      exact ⟨_,first,path_cat middle (.next next rest)⟩
  · rintro ⟨first,step,more⟩
    have finish (x y : Nat) (path : Path (structural s) x y)
        (hx : x ∈ rawStructuralPool496 s site) :
        x = y ∨ Walk (initialRawStructuralGraph496 s site) x y := by
      induction path with
      | refl => exact .inl rfl
      | next step _ ih =>
        have part := Walk.step ((initial_raw_structural_graph_exact496 s site _ _).mpr ⟨hx,step⟩)
        rcases ih (raw_descendant_is_in_pool496 step) with rfl|tail
        · exact .inr part
        · exact .inr (.along part tail)
    have initial := Walk.step ((initial_raw_structural_graph_exact496 s site _ _).mpr ⟨aIn,step⟩)
    rcases finish first b more (raw_descendant_is_in_pool496 step) with rfl|tail
    · exact initial
    · exact .along initial tail

def checkRawSiteCycle496 (s : State) (site : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let walk := FiniteClosure496.run pool (initialRawStructuralGraph496 s site)
  let equivalent := rawAliasGraph496 s
  pool.any (fun last => walk site last && equivalent last site)

theorem check_raw_site_cycle_exact496 (s : State) (site : Nat) :
    checkRawSiteCycle496 s site = true ↔ AliasCycle s (observed s) site := by
  simp only [checkRawSiteCycle496,List.any_eq_true,Bool.and_eq_true,raw_alias_graph_exact496,
    FiniteClosure496.run_exact (raw_structural_graph_contained496 s site)]
  have siteIn : site ∈ rawStructuralPool496 s site := List.mem_cons_self
  constructor
  · rintro ⟨last,_,walk,back⟩
    obtain ⟨first,step,path⟩ := (raw_nonempty_walk_exact496 s site site last siteIn).mp walk
    exact ⟨first,last,step,path,back⟩
  · rintro ⟨first,last,step,path,back⟩
    have reaches := (raw_nonempty_walk_exact496 s site site last siteIn).mpr ⟨first,step,path⟩
    have goes := FiniteClosure496.close_complete (raw_structural_graph_contained496 s site) reaches
    have lastIn := (FiniteClosure496.close_contained (raw_structural_graph_contained496 s site) _
      _ _ goes).2
    exact ⟨last,lastIn,reaches,back⟩

def checkRawDemandCycle496 (s : State) (d : Demand) : Bool :=
  d.arguments.any fun arg => checkRawSiteCycle496 s arg.lower

theorem check_raw_demand_cycle_exact496 (s : State) (d : Demand) :
    checkRawDemandCycle496 s d = true ↔ RootRecurs s d := by
  simp only [checkRawDemandCycle496,List.any_eq_true,check_raw_site_cycle_exact496,RootRecurs]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
