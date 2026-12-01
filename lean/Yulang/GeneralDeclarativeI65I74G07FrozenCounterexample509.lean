import Yulang.GeneralDeclarativeI65I74G07UnretainedEvents509

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open GeneralDeclarativeI65 (NamedMixedOutput401 B6MixedRhs401
  NamedMixedReceipt401 named_mixed_output_is_fixed_equation401 evaluateMixedRhs401 sourceRead401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDictionaryAssociatedProvenance (Body)
open CommonRoleOutermostResolver (Dictionary)
open CommonNominalFullCarrier (Equivalent Subtype)
open CandidateTape485 (roster_cell_reads_exactly_its_two_original_slots485)
open Checker408 (Result)
open SourceSupport502 (fixed_guarded_source_supply_holds_on_independent_original_stages507)

def site509 : OriginalResidualSite508 problem509 :=
  ⟨parentFrame509,0,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    0,.record 20 (.var 7) (.record 40 (.var 8) (.var 9)),rfl,⟨0,0,0⟩,rfl,
    [(20,.var 7),(40,.var 8)],9,(read_head_fields_keeps_exact_written_order_and_binder508 ..).mp rfl,
    by simp,by decide⟩

def actualUse509 : OriginalResidualUse508 site509 where
  clauseIndex := 0
  clause := ⟨44,8,[.var 9],[]⟩
  clauseAt := rfl
  argumentIndex := 0
  pattern := .var 9
  patternAt := rfl
  usesBinder := by decide
  child := child509
  childAt := rfl
  childArgument := ⟨21,21,21⟩
  argumentAt := rfl

def originalEndpoint509 : EndpointShape508 := ⟨front509++back509,stop509,selected509⟩
def path509 : EndpointPath508 := .nextRows (.authored 0) 2 (.endHere (.authored 1) 3)

theorem actual_residual_values_are_independently_backed509 :
    ResidualInputs508 ledger509 site509 originalEndpoint509 originalEndpoint509 := by
  have source := replayed_endpoint_path_checks_the_exact_only_authored_route508
    ledger509 0 path509 (front509++back509) stop509 (by rfl)
  exact ⟨⟨.refl 0,.refl 0⟩,source,source,rfl,rfl⟩

def namedEvidence509 : NamedPaths508 :=
  let mode : NamedModeReceipt508 := ⟨path509,.authored 2,.authored 3⟩
  ⟨mode,mode,mode⟩

theorem actual_named_where_of_the_counterexample_is_independent509 :
    OriginalNamedSubtraction508 ledger509 site509 originalEndpoint509 originalEndpoint509 ∧ G07WhereInputs508 actualUse509 := by
  have h : checkNamedWhere508 ledger509 site509 originalEndpoint509 originalEndpoint509 actualUse509.key
      namedEvidence509 = true := by decide +kernel
  have good := (exact_named_where_receipt_targets_the_same_original_child508 ..).mp ⟨namedEvidence509,h⟩
  refine ⟨good.1,?_⟩
  obtain ⟨u,eq,truth⟩ := good.2
  have i := congrArg G07UseKey508.clauseOrdinal eq
  have j := congrArg G07UseKey508.argumentOrdinal eq
  have locate := locate_residual_where_use_preserves_the_whole_actual_use508 u
  change u.clauseIndex = actualUse509.clauseIndex at i
  change u.argumentIndex = actualUse509.argumentIndex at j
  rw [i,j,locate_residual_where_use_preserves_the_whole_actual_use508 actualUse509] at locate
  exact (Option.some.inj locate).symm ▸ truth

def selectedResult509 : Result :=
  ⟨GeneralDeclarativeWitnessTree349.dictionaryTree fullDict509,.selected fullDict509,
   exactTreeWrites508 selectedTree509⟩

def selectedReport509 : G07Report508 :=
  .selected site509.key originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509

theorem the_frozen_selected_report_has_a_real_original_tree_and_write509 :
    ExactResidualReport508 problem509 ledger509 selectedReport509 :=
  ⟨rootSafe509,site509,actualUse509,fullDict509,selectedTree509,rfl,rfl,rfl,rfl,rfl,rfl,
    actual_residual_values_are_independently_backed509,
    actual_named_where_of_the_counterexample_is_independent509.1,
    actual_named_where_of_the_counterexample_is_independent509.2⟩

theorem every_readable_root_plan_is_the_same_literal_int509 (ord : Nat)
    (i : Fin root509.demand.outputs.length) (body : Body)
    (plan : B6MixedRhs401 core509 false (normalize (bodyPattern body)))
    (typed : atlas509.read root509 ord i body = some plan)
    (m : I72.Model) (slots : Nat → Option Capture) :
    evaluateMixedRhs401 (sourceRead401 m slots) plan = some (.base .int) := by
  change (if (root509.occurrence == [61,4] && ord == 0 && i.val == 0) then
    if h : body = .explicit explicit509 then some (h.symm ▸ plan509) else none else none) = some plan at typed
  split at typed
  next present =>
    split at typed
    next same =>
      subst body
      cases Option.some.inj typed
      rfl
    next none => contradiction
  next none => contradiction

theorem every_original_root_event_emits_int_to_the_same_address509
    (e : Event problem509.old.state root509) (i : Fin root509.demand.outputs.length) (m : I72.Model) :
    (e.outputs i).receipt.actualEquation m = some (89,.base .int) := by
  let out := e.outputs i
  obtain ⟨t,event,typed⟩ := named_mixed_output_is_fixed_equation401 out m
  have literal := every_readable_root_plan_is_the_same_literal_int509 e.frame.ordinal i out.body out.plan
    out.originalTyped m (e.frame.slots out.body)
  have same := Option.some.inj (typed.symm.trans literal)
  subst t
  have eq : i = ⟨0,by decide⟩ := Fin.eq_of_val_eq (show i.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  subst i
  exact event

theorem str_is_not_equivalent_to_the_real_int_rhs509 :
    ¬ Equivalent (.base .str) (.base .int) := by
  intro wrong
  let e : CommonNominalFullDemand.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have x := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp (wrong.1 0)
    0 e (.base .int) (show CommonNominalFullDemand.ProbeAt Common.rowLe 0 e (.base .int) (.base .int) from rfl)
  change Inference.Base.str = .int at x
  cases x

theorem no_root_event_can_retain_the_original_output_in_the_str_model509
    (e : Event problem509.old.state root509) : ¬ FixedTargets (model509 .str) e := by
  intro h
  let i : Fin root509.demand.outputs.length := ⟨0,by decide⟩
  obtain ⟨v,look,eq⟩ := h i
  have rhs := every_original_root_event_emits_int_to_the_same_address509 e i (model509 .str)
  have same := congrArg Prod.snd (Option.some.inj (look.symm.trans rhs))
  change v = .base .int at same
  subst v
  exact str_is_not_equivalent_to_the_real_int_rhs509 eq

theorem even_an_alternate_event_cannot_supply_the_reported_dictionary509 (d : Dictionary) :
    ¬ DictionaryEvidence problem509.old.state (model509 .str) root509 d := by
  intro h
  cases h with
  | node e _ fixed _ => exact no_root_event_can_retain_the_original_output_in_the_str_model509 e fixed
  | endpointLeaf e _ _ =>
    have len := congrArg List.length e.out.request
    change 2 = 1 at len
    omega

theorem original_selected_report_has_no_evidence_in_a_real_full_model509 :
    ¬ ExactResidualEvidence508 problem509 ledger509 (model509 .str) selectedReport509 := by
  rintro ⟨_,_,d,_,_,_,_,_,_,_,_,_,_,dict⟩
  exact even_an_alternate_event_cannot_supply_the_reported_dictionary509 d dict

theorem frozen_G07Goal_is_false_without_original_target_retention509 : ¬ G07Goal := by
  intro claims
  obtain ⟨check,_,_,_,_,exactScope⟩ := claims
    fixed_guarded_source_supply_holds_on_independent_original_stages507 problem509
  have scope := exactScope ledger509 selectedReport509
  obtain ⟨w,accepted⟩ := scope.2 the_frozen_selected_report_has_a_real_original_tree_and_write509
  exact original_selected_report_has_no_evidence_in_a_real_full_model509
    ((scope.1 w accepted).2 _ (both_target_assignments_fit_the_full_snapshot_with_no_retention509 .str))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
