import Yulang.GeneralDeclarativeI65I74G07ReadOriginalOutputs509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

structure PositionedHit510 {s q rows} (t : CandidateTape s q rows) where
  row : Declaration
  candidate : AuthoredCandidate s q row
  index : Nat
  stored : StoredAt395 t candidate index

def PositionedHit510.later {s q rows row}
    {t : CandidateTape s q rows} (a : Assessment s q row)
    (h : PositionedHit510 t) : PositionedHit510 (.next a t) :=
  ⟨h.row,h.candidate,h.index+1,.later a h.stored⟩

/-- Keep original positions even when a member of the tape was not a hit. -/
def positionedHits510 {s q rows} (t : CandidateTape s q rows) :
    List (PositionedHit510 t) :=
  match t with
  | .nil => []
  | .next (.matched h) rest =>
    ⟨_,h,0,.here h rest⟩ :: (positionedHits510 rest).map (PositionedHit510.later (.matched h))
  | .next (.incompatible h) rest =>
    (positionedHits510 rest).map (PositionedHit510.later (.incompatible h))
  | .next (.waiting h) rest =>
    (positionedHits510 rest).map (PositionedHit510.later (.waiting h))

theorem positioned_hits_project_to_the_entire_original_live_scan510 {s q rows}
    (t : CandidateTape s q rows) :
    (positionedHits510 t).map PositionedHit510.row = t.live := by
  induction t with
  | nil => rfl
  | next a rest ih =>
    cases a <;> simp [positionedHits510,CandidateTape.live,List.map_map,
      Function.comp_def,PositionedHit510.later,ih]

theorem every_positioned_hit_reads_its_actual_visible_row510 {s q rows}
    {t : CandidateTape s q rows} (h : PositionedHit510 t) :
    rows[h.index]? = some h.row :=
  stored_at_has_original_row395 h.stored

theorem every_independent_actual_match_occurs_at_its_own_physical_slot510 {s q rows row i}
    {t : CandidateTape s q rows} {c : AuthoredCandidate s q row}
    (atI : StoredAt395 t c i) : (⟨row,c,i,atI⟩ : PositionedHit510 t) ∈ positionedHits510 t := by
  induction atI with
  | here c rest => exact List.mem_cons_self
  | later a atJ ih =>
    cases a with
    | matched h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    | incompatible h => exact List.mem_map.mpr ⟨_,ih,rfl⟩
    | waiting h => exact List.mem_map.mpr ⟨_,ih,rfl⟩

def readPositionedOrigin510 {s q} {t : CandidateTape s q (visible s q)}
    (h : PositionedHit510 t) : Option (SelectedHeadOrigin395 (row := h.row) t) := do
  let rs := (authoredRegistry s.current).declarations
  let test := fun d : Declaration => d.role == q.demand.role
  if atRaw : (unfilterOrdinal395 test rs h.index).isSome then
    let j := (unfilterOrdinal395 test rs h.index).get atRaw
    if old : rs[j]? = some h.row then
      some ⟨h.candidate,h.index,j,h.stored,(Option.some_get atRaw).symm,old⟩
    else none
  else none

theorem each_positioned_hit_reads_the_original_unfiltered_candidate510 {s q}
    {t : CandidateTape s q (visible s q)} (h : PositionedHit510 t) :
    ∃ o, readPositionedOrigin510 h = some o ∧
      o.pick = h.candidate ∧ o.visibleOrdinal = h.index := by
  obtain ⟨j,raw,old⟩ :=
    unfilterOrdinal395_exact _ _ h.index (every_positioned_hit_reads_its_actual_visible_row510 h)
  exact ⟨⟨h.candidate,h.index,j,h.stored,raw,old⟩,by simp [readPositionedOrigin510,raw,old],rfl,rfl⟩

theorem read_origin_uses_only_the_input_position_and_capture510 {s q}
    {t : CandidateTape s q (visible s q)} (h : PositionedHit510 t)
    {o} (got : readPositionedOrigin510 h = some o) :
    o.pick = h.candidate ∧ o.visibleOrdinal = h.index := by
  obtain ⟨expected,atExpected,same⟩ := each_positioned_hit_reads_the_original_unfiltered_candidate510 h
  cases Option.some.inj (got.symm.trans atExpected)
  exact same

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
