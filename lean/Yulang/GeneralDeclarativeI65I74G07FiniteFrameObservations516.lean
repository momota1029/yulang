import Yulang.GeneralDeclarativeI65I74G07OriginalFrameExtraction516

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarations (Declaration DeclarationChecked Clause OutputBinder)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeProducedNames325 (locate table output)
open GeneralDeclarativeFrameReadback325 (placeById sourceNames)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeSourceEmission322 (Names useArg useOutput inputs demand)
open GeneralDeclarationPatterns (Pattern normalize)

structure SameActualPlacement516 (d : Declaration) (x y : Placement) : Prop where
  argument : ∀ c ∈ d.requirements, ∀ i < c.arguments.length, x.compound c i = y.compound c i
  equation : ∀ c ∈ d.requirements, ∀ e ∈ c.outputs, x.targets c e.id = y.targets c e.id

private theorem find_written_clause_with_unique_id516 (cs : List Clause) (nodup : (cs.map Clause.id).Nodup)
    (c : Clause) (found : c ∈ cs) : cs.find? (fun u => u.id == c.id) = some c := by
  induction cs with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp found with rfl|seen
    · simp
    · have h := List.nodup_cons.mp nodup
      have no : head.id ≠ c.id := by
        intro same
        have hit : c.id ∈ tail.map Clause.id := List.mem_map.mpr ⟨c,seen,rfl⟩
        exact h.1 (same.symm ▸ hit)
      simp [beq_eq_false_iff_ne.mpr no,ih h.2 seen]

theorem exact_placement_reads_agree_at_each_original_output_binder516
    {d : Declaration} {x y : Placement} (same : SameActualPlacement516 d x y)
    (checked : DeclarationChecked constructors roles d) :
    ∀ b ∈ d.outputBinders, placeById d x b.clause b.equation = placeById d y b.clause b.equation := by
  intro b hb
  obtain ⟨c,hc,hid,e,he,heq,_⟩ := checked.produced b hb
  have reads : d.requirements.find? (fun u => u.id == b.clause) = some c := by
    rw [← hid]
    exact find_written_clause_with_unique_id516 d.requirements checked.identified.1 c hc
  simp only [placeById,reads,Option.map_some,Option.getD_some,← heq,same.equation c hc e he]

private theorem same_placed_names_have_the_same_output_address_lookup516
    (bs : List OutputBinder) (p q : Nat → Nat → Nat)
    (same : ∀ b ∈ bs, p b.clause b.equation = q b.clause b.equation) (n : Nat) :
    locate bs p n = locate bs q n := by
  induction bs with
  | nil => rfl
  | cons first rest ih =>
    unfold locate
    by_cases h : first.name = n
    · simp [h,same first List.mem_cons_self]
    · simp [h,ih (fun b hb => same b (List.mem_cons_of_mem _ hb))]

theorem derived_output_addresses_agree_globally_from_the_finitely_used_placements516
    {d : Declaration} {x y : Placement} (same : SameActualPlacement516 d x y)
    (checked : DeclarationChecked constructors roles d) (l r : Nat → Capture) :
    (sourceNames d x l).output = (sourceNames d y r).output := by
  funext n
  unfold sourceNames table output
  change (locate d.outputBinders (placeById d x) n).getD 0 =
    (locate d.outputBinders (placeById d y) n).getD 0
  rw [same_placed_names_have_the_same_output_address_lookup516 _ _ _
    (exact_placement_reads_agree_at_each_original_output_binder516 same checked)]

theorem reading_variable_slots_uses_only_input_names_and_actual_produced_outputs516
    {d : Declaration} {x y : Placement} (same : SameActualPlacement516 d x y)
    (checked : DeclarationChecked constructors roles d) (l r : Nat → Capture)
    (input : ∀ n ∈ d.inputNames, l n = r n) (n : Nat)
    (used : n ∈ d.inputNames ∨ n ∈ d.outputNames) :
    (sourceNames d x l).input n = (sourceNames d y r).input n := by
  by_cases out : n ∈ d.outputNames
  · have addr := congrFun (derived_output_addresses_agree_globally_from_the_finitely_used_placements516 same checked l r) n
    change output d (placeById d x) n = output d (placeById d y) n at addr
    simp [sourceNames,table,out,addr]
  · simp [sourceNames,table,out,input n (used.resolve_right out)]

private theorem input_demand_list_uses_only_the_original_positions516
    (L R : Names) (x y : Nat → Capture) (first : Nat) (ps : List Pattern)
    (names : ∀ p ∈ ps, ∀ n, normalize p = .var n → L.input n = R.input n)
    (points : ∀ i, first ≤ i → i < first+ps.length → x i = y i) :
    inputs L x first ps = inputs R y first ps := by
  induction ps generalizing first with
  | nil => rfl
  | cons p tail ih =>
    have head : useArg L (x first) p = useArg R (y first) p := by
      unfold useArg
      have px : x first = y first := points first (Nat.le_refl _) (by simp)
      cases h : normalize p with
      | var n => exact names p List.mem_cons_self n h
      | _ => exact px
    have next := ih (first+1) (fun p hp => names p (List.mem_cons_of_mem _ hp))
      (fun i low high => points i (by omega) (by simp only [List.length_cons]; omega))
    change useArg L (x first) p :: inputs L x (first+1) tail =
      useArg R (y first) p :: inputs R y (first+1) tail
    rw [head,next]

theorem same_finite_emission_fields_yield_the_entire_original_clause_demand516
    {d : Declaration} {x y : Placement} (same : SameActualPlacement516 d x y)
    (checked : DeclarationChecked constructors roles d) (l r : Nat → Capture)
    (input : ∀ n ∈ d.inputNames, l n = r n) (c : Clause) (used : c ∈ d.requirements) :
    demand d c (sourceNames d x l) (x.compound c) (x.targets c) =
      demand d c (sourceNames d y r) (y.compound c) (y.targets c) := by
  have arguments :
      inputs (sourceNames d x l) (x.compound c) 0 c.arguments =
        inputs (sourceNames d y r) (y.compound c) 0 c.arguments := by
    apply input_demand_list_uses_only_the_original_positions516
    · intro p hp n h
      have name : n ∈ d.inputNames := checked.scope.1 c used n
        (GeneralDeclarativeProducedNames325.enters_normal hp h)
      exact reading_variable_slots_uses_only_input_names_and_actual_produced_outputs516 same checked l r input n (.inl name)
    · intro i _ bound
      exact same.argument c used i (by simpa using bound)
  have values := derived_output_addresses_agree_globally_from_the_finitely_used_placements516 same checked l r
  have outputs :
      c.outputs.map (useOutput d (sourceNames d x l) (x.targets c)) =
        c.outputs.map (useOutput d (sourceNames d y r) (y.targets c)) := by
    apply List.map_congr_left
    intro e hit
    unfold useOutput GeneralDeclarationDemands.outputTarget
    have eq := same.equation c used e hit
    cases h : normalize e.rhs <;> simp [eq,GeneralDeclarativeSourceEmission322.Names.old,values]
  unfold demand
  rw [arguments,outputs]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
