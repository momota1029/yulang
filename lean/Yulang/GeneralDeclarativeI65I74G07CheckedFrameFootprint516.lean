import Yulang.GeneralDeclarativeI65I74G07FiniteFrameObservations516

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarations (Declaration DeclarationChecked Clause)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeFrameReadback325 (sourceNames)
open GeneralDictionaryAssociatedProvenance (Body)

def emptyFootprintCapture516 : Capture := ⟨0,0,0⟩

structure OriginalClauseFootprint516 where
  original : Clause
  argumentSlots : List Capture
  equationSlots : List (Nat × Nat)

structure OriginalFrameFootprint516 where
  captures : List (Nat × Capture)
  whereSlots : List OriginalClauseFootprint516

def captureWhereFootprint516 (pl : Placement) (cl : Clause) : OriginalClauseFootprint516 :=
  ⟨cl,List.ofFn (fun i : Fin cl.arguments.length => pl.compound cl i.val),
    cl.outputs.map (fun eq => (eq.id,pl.targets cl eq.id))⟩

/-- The declarative where read compiles the raw source pattern; names
erased by normalization still have to be preserved for that read. -/
def originalInputFootprintNames516 (d : Declaration) : List Nat :=
  d.inputNames ++ d.requirements.flatMap
    (fun c => GeneralDeclarationPatterns.variablesArgs c.arguments)

def captureOriginalFootprint516 {s q} (f : AuthoredBodyFrame393 s q) : OriginalFrameFootprint516 :=
  ⟨(originalInputFootprintNames516 f.decl).map (fun n => (n,f.input n)),
    f.decl.requirements.map (captureWhereFootprint516 f.placement)⟩

def decodePlacementFootprint516 (f : OriginalFrameFootprint516) : Placement :=
  let lookup := fun clause => f.whereSlots.find? (fun row => decide (row.original = clause))
  ⟨fun c i => ((lookup c).bind fun row => row.argumentSlots[i]?).getD emptyFootprintCapture516,
   fun c i => ((lookup c).bind fun row => row.equationSlots.lookup i).getD 0⟩

def decodeInputFootprint516 (f : OriginalFrameFootprint516) (n : Nat) : Capture :=
  (f.captures.lookup n).getD emptyFootprintCapture516

private theorem lookup_of_finite_addresses_returns_its_authoritative_value516 {α : Type}
    (keys : List Nat) (value : Nat → α) (n : Nat) (used : n ∈ keys) :
    (keys.map fun k => (k,value k)).lookup n = some (value n) := by
  induction keys with
  | nil => contradiction
  | cons first rest ih =>
    by_cases h : n = first
    · subst first
      simp
    · have mem := (List.mem_cons.mp used).resolve_left h
      simp [List.lookup,beq_eq_false_iff_ne.mpr h,ih mem]

private theorem original_clause_is_found_when_it_was_actually_written516
    (cs : List Clause) (pl : Placement) (c : Clause) (written : c ∈ cs) :
    (cs.map (captureWhereFootprint516 pl)).find? (fun r => decide (r.original = c)) =
      some (captureWhereFootprint516 pl c) := by
  induction cs with
  | nil => contradiction
  | cons first rest ih =>
    by_cases h : first = c
    · subst first
      simp [captureWhereFootprint516]
    · have mem := (List.mem_cons.mp written).resolve_left (Ne.symm h)
      simp [captureWhereFootprint516,h,ih mem]

theorem decoding_finite_where_rows_keeps_every_original_position_and_id516
    {s q} (f : AuthoredBodyFrame393 s q) :
    SameActualPlacement516 f.decl (decodePlacementFootprint516 (captureOriginalFootprint516 f)) f.placement := by
  constructor
  · intro c hc i hi
    unfold decodePlacementFootprint516 captureOriginalFootprint516
    simp only [original_clause_is_found_when_it_was_actually_written516 _ _ _ hc,Option.bind_some,
      captureWhereFootprint516,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
  · intro c hc eq heq
    have observed := lookup_of_finite_addresses_returns_its_authoritative_value516
      (c.outputs.map (·.id)) (f.placement.targets c) eq.id
      (List.mem_map.mpr ⟨eq,heq,rfl⟩)
    simp only [List.map_map,Function.comp_def] at observed
    unfold decodePlacementFootprint516 captureOriginalFootprint516
    simp only [original_clause_is_found_when_it_was_actually_written516 _ _ _ hc,Option.bind_some,
      captureWhereFootprint516,observed,Option.getD_some]

theorem decoding_finite_captures_keeps_all_original_footprint_names516
    {s q} (f : AuthoredBodyFrame393 s q) (n : Nat) (inScope : n ∈ originalInputFootprintNames516 f.decl) :
    decodeInputFootprint516 (captureOriginalFootprint516 f) n = f.input n := by
  simp only [decodeInputFootprint516,captureOriginalFootprint516,
    lookup_of_finite_addresses_returns_its_authoritative_value516 _ _ _ inScope,Option.getD_some]

theorem decoding_finite_captures_keeps_all_original_input_binders516
    {s q} (f : AuthoredBodyFrame393 s q) (n : Nat) (inScope : n ∈ f.decl.inputNames) :
    decodeInputFootprint516 (captureOriginalFootprint516 f) n = f.input n :=
  decoding_finite_captures_keeps_all_original_footprint_names516 f n
    (List.mem_append_left _ inScope)

def restoreFiniteOriginalFrame516 {s q} (f : AuthoredBodyFrame393 s q) :
    AuthoredBodyFrame393 s q :=
  let finite := captureOriginalFootprint516 f
  {f with placement := decodePlacementFootprint516 finite, input := decodeInputFootprint516 finite}

theorem restored_original_frame_has_exactly_the_same_written_clauses_and_demands516
    {s q} (f : AuthoredBodyFrame393 s q)
    (checked : DeclarationChecked constructors roles f.decl) :
    (restoreFiniteOriginalFrame516 f).clauses = f.clauses := by
  change f.decl.requirements.map (restoreFiniteOriginalFrame516 f).whereFor =
    f.decl.requirements.map f.whereFor
  apply List.map_congr_left
  intro c hc
  exact congrArg (GeneralDeclarativeI65.LiteralWhereEntry.mk c)
    (same_finite_emission_fields_yield_the_entire_original_clause_demand516
      (decoding_finite_where_rows_keeps_every_original_position_and_id516 f)
      checked _ _ (decoding_finite_captures_keeps_all_original_input_binders516 f) c hc)

theorem restored_original_frame_keeps_every_where_occurrence_and_its_entire_demand516
    {s q} (f : AuthoredBodyFrame393 s q)
    (checked : DeclarationChecked constructors roles f.decl) :
    frameWhereKids400 (restoreFiniteOriginalFrame516 f) = frameWhereKids400 f := by
  simp only [frameWhereKids400,restored_original_frame_has_exactly_the_same_written_clauses_and_demands516 f checked]

theorem restored_original_frame_keeps_every_lexical_slot_for_every_output_body516
    {s q} (f : AuthoredBodyFrame393 s q)
    (checked : DeclarationChecked constructors roles f.decl) :
    ∀ body : Body, (restoreFiniteOriginalFrame516 f).slots body = f.slots body := by
  intro body
  have caps : (restoreFiniteOriginalFrame516 f).captures = f.captures := by
    unfold AuthoredBodyFrame393.captures
    change (f.decl.inputNames ++ f.decl.outputNames).map _ =
      (f.decl.inputNames ++ f.decl.outputNames).map _
    apply List.map_congr_left
    intro n hit
    apply congrArg (Prod.mk n)
    exact reading_variable_slots_uses_only_input_names_and_actual_produced_outputs516
      (decoding_finite_where_rows_keeps_every_original_position_and_id516 f)
      checked _ _ (decoding_finite_captures_keeps_all_original_input_binders516 f) n (List.mem_append.mp hit)
  cases body with
  | explicit =>
    funext k
    change (restoreFiniteOriginalFrame516 f).captures.lookup k = f.captures.lookup k
    rw [caps]
  | default => rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
