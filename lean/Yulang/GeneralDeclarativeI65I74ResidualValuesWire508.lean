import Yulang.GeneralDeclarativeI65I74ResidualEndpointWire508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485 (rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeOrderedRecord326 (order)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496)

private def valueOnlyCapture508 : Capture := ⟨0,0,0⟩

/-- Only the body ordinal and declaration membership of this frame are
observed by the value lane. No placeholder capture is returned as evidence
for the selected lane. -/
def readOriginalValueSite508 (p : FullProblem) (i j : Nat) :
    Option (OriginalResidualSite508 p) := do
  if r : (rosterCell485 p i).isSome then
    let cell := (rosterCell485 p i).get r
    have roster := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp
      (Option.some_get r).symm
    let a : AuthoredBodyFrame393 p.old.state.core p.old.root :=
      ⟨cell.1,cell.2,roster.2.2,List.mem_of_getElem? roster.1,
        ⟨fun _ _ => valueOnlyCapture508, fun _ _ => 0⟩, fun _ => valueOnlyCapture508⟩
    if hp : (cell.2.head[j]?).isSome then
      let pat := (cell.2.head[j]?).get hp
      if arg : (p.old.root.demand.arguments[j]?).isSome then
        let cap := (p.old.root.demand.arguments[j]?).get arg
        if fields : (readHeadFields508 (normalize pat)).isSome then
          let pair := (readHeadFields508 (normalize pat)).get fields
          if ok : pair.1 ≠ [] ∧ (pair.1.map Prod.fst).Nodup then
            some ⟨a,i,roster,j,pat,(Option.some_get hp).symm,cap,(Option.some_get arg).symm,
              pair.1,pair.2,
              (read_head_fields_keeps_exact_written_order_and_binder508 ..).mp
                (Option.some_get fields).symm,ok.1,ok.2⟩
          else none
        else none
      else none
    else none
  else none

theorem every_actual_value_site_has_its_exact_public_key508
    {p : FullProblem} (a : OriginalResidualSite508 p) :
    ∃ b, readOriginalValueSite508 p a.index a.headArgument = some b ∧
      b.valueKey = a.valueKey ∧ b.input = a.input ∧ b.labels = a.labels := by
  have roster := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr a.roster
  have fields := (read_head_fields_keeps_exact_written_order_and_binder508 ..).mpr a.decomposition
  simp [readOriginalValueSite508,roster,a.headAt,a.inputAt,fields,a.nonempty,a.distinct,
    OriginalResidualSite508.valueKey,OriginalResidualSite508.labels]

def readEndpointShape508 {p : FullProblem} (s : SourceLedger502 p) (name : Nat)
    (labels : List Nat) (w : EndpointPath508) : Option EndpointShape508 := do
  let (rows,ending) ← readEndpointPath508 s name w
  let ordered ← order (CommonRoleCanonicalRows.normalize rows) labels
  pure ⟨rows,ending,ordered⟩

theorem exact_endpoint_shape_uses_actual_route_and_order508 {p : FullProblem}
    (s : SourceLedger502 p) (name : Nat) (labels : List Nat) (target : EndpointShape508) :
    (∃ w, readEndpointShape508 s name labels w = some target) ↔
      AuthoredEndpoint508 s name target.rows target.ending ∧
      order (CommonRoleCanonicalRows.normalize target.rows) labels = some target.fields := by
  constructor
  · rintro ⟨w,ran⟩
    simp only [readEndpointShape508,bind,Option.bind_eq_some_iff,Option.pure_def] at ran
    obtain ⟨⟨rows,ending⟩,got,fs,ord,found⟩ := ran
    have same := Option.some.inj found
    subst target
    exact ⟨replayed_endpoint_path_checks_the_exact_only_authored_route508 s name w rows ending got,ord⟩
  · rintro ⟨src,ordered⟩
    obtain ⟨w,found⟩ := (endpoint_path_existence_is_exact_for_open_or_closed_authored_read508 ..).mpr src
    exact ⟨w,by cases target; simp_all [readEndpointShape508]⟩

structure ValuePaths508 where
  lo : EndpointPath508
  hi : EndpointPath508

def checkValueReport508 {p : FullProblem} (s : SourceLedger502 p)
    (key : G07ValueKey508) (lo hi : EndpointShape508) (w : ValuePaths508) : Bool :=
  match readOriginalValueSite508 p key.index key.argument with
  | none => false
  | some found =>
    decide (found.valueKey = key) &&
    (checkGeneralWhereBounds496 p.old.state.core.current.ordinary found.input &&
      (decide (readEndpointShape508 s found.input.lower found.labels w.lo = some lo) &&
       decide (readEndpointShape508 s found.input.upper found.labels w.hi = some hi)))

theorem complete_value_receipts_are_exactly_backed_record_subtractions508
    {p : FullProblem} (s : SourceLedger502 p) (key : G07ValueKey508) (lo hi : EndpointShape508) :
    (∃ w, checkValueReport508 s key lo hi w = true) ↔
      ∃ a : OriginalResidualSite508 p, a.valueKey = key ∧ ResidualInputs508 s a lo hi := by
  constructor
  · rintro ⟨w,ran⟩
    cases atSite : readOriginalValueSite508 p key.index key.argument with
    | none => simp [checkValueReport508,atSite] at ran
    | some a =>
      simp only [checkValueReport508,atSite,Bool.and_eq_true,decide_eq_true_eq] at ran
      obtain ⟨eq,bounds,hlo,hhi⟩ := ran
      obtain ⟨l,ol⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mp ⟨w.lo,hlo⟩
      obtain ⟨r,oh⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mp ⟨w.hi,hhi⟩
      exact ⟨a,eq,⟨(check_general_where_bounds_exact496 ..).mp bounds,l,r,ol,oh⟩⟩
  · rintro ⟨a,rfl,src⟩
    obtain ⟨b,atSite,keySame,inSame,labelsSame⟩ := every_actual_value_site_has_its_exact_public_key508 a
    obtain ⟨wl,rl⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mpr ⟨src.lower,src.orderedLower⟩
    obtain ⟨wh,rh⟩ := (exact_endpoint_shape_uses_actual_route_and_order508 ..).mpr ⟨src.upper,src.orderedUpper⟩
    refine ⟨⟨wl,wh⟩,?_⟩
    change checkValueReport508 s a.valueKey lo hi ⟨wl,wh⟩ = true
    unfold checkValueReport508
    change (match readOriginalValueSite508 p a.index a.headArgument with | _ => _) = true
    simp [show (a.valueKey).index = a.index from rfl,
      show (a.valueKey).argument = a.headArgument from rfl,atSite,keySame,inSame,labelsSame,
      (check_general_where_bounds_exact496 ..).mpr src.bounds,rl,rh]

theorem accepted_values_have_the_original_residual_meaning_in_every_old_fit508
    {p : FullProblem} (s : SourceLedger502 p) (key : G07ValueKey508)
    (lo hi : EndpointShape508) (w : ValuePaths508) (ran : checkValueReport508 s key lo hi w = true)
    (m : I72.Model) (fit : Fits p.old.state m) : ExactResidualEvidence508 p s m (.values key lo hi) := by
  obtain ⟨a,eq,src⟩ := (complete_value_receipts_are_exactly_backed_record_subtractions508 ..).mp ⟨w,ran⟩
  exact ⟨a,eq,src,exact_residual_value_and_interval_do_not_invent_a_center_row508 src m fit⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
