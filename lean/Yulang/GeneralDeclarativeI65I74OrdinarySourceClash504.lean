import Yulang.GeneralDeclarativeI65I74OrdinaryPairedModelTransport504
import Yulang.GeneralDeclarativeI65I74ScopedTagBridgeReceipt504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHeadMeaning ModeWindow)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDictionaryInspectionHeads215 (tagged_equivalent tag_subtype)
open CommonNominalFullCarrier (subtype_refl)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- This only excludes the declared lane at the selected original argument.
The independent backed-row and paired-path judgment remains KnownClash502. -/
def OrdinaryOnlySourceSite504 (p : FullProblem) (key : G06ConflictKey498) (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    ¬ Nonempty (ModeWindow p.old.state.core arg pat)

def checkOriginalOrdinaryOnly504 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,_) => !anyAuthorisedNativeWindow504 p.old.state.core arg pat

theorem ordinary_only_source_selection_is_exact_on_the_original_head504 (p : FullProblem) (key : G06ConflictKey498) :
    checkOriginalOrdinaryOnly504 p key = true ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryOnlySourceSite504 p key d := by
  constructor
  · intro yes
    cases read : readOrdinaryRoot504 p key with
    | none => simp [checkOriginalOrdinaryOnly504,read] at yes
    | some data =>
      obtain ⟨pat,arg,code⟩ := data
      obtain ⟨d,roster,pAt,aAt,address,compiled⟩ := (exact_root_locator504 ..).mp read
      simp only [checkOriginalOrdinaryOnly504,read,Bool.not_eq_true'] at yes
      exact ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,
        (false_native_window_search_excludes_exactly_the_original_window504 ..).mp yes⟩
  · rintro ⟨d,roster,pat,arg,code,pAt,aAt,address,compiled,escape⟩
    have read := (exact_root_locator504 p key pat arg code).mpr ⟨d,roster,pAt,aAt,address,compiled⟩
    simp [checkOriginalOrdinaryOnly504,read,
      (false_native_window_search_excludes_exactly_the_original_window504 ..).mpr escape]

/-- A local source guard may establish absence of a native read in
some more precise way than eliminating every mode window. It is quantified
over every capture, not derived from a selected model or a computed verdict. -/
def NoCompatibleDeclaredHead504 (p : FullProblem) (key : G06ConflictKey498)
    (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    ∀ (capture : Nat → Capture) (window : ModeWindow p.old.state.core arg pat) found,
      GeneralDeclarativeI65.DeepRead p.old.state.core capture false
        (GeneralDeclarationPatterns.normalize pat) window.lower.endpoint window.upper.endpoint found → False

theorem an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (roster : OriginalRosterCell485 p key.index (key.ordinal,d))
    (known : KnownClash502 s key) (ordinary : NoCompatibleDeclaredHead504 p key d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ ModelHead502 p m d := by
  rintro ⟨capture,all⟩
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503 known m fit
  obtain ⟨decl,pat,arg,code,leaf,path,otherRoster,pAt,aAt,_,compiled,written,goodTag,physical,_,_,_,distinct⟩ := known
  have sameDecl : decl = d := congrArg Prod.snd
    (Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr otherRoster).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster)))
  subst decl
  obtain ⟨pat',arg',_,pAt',aAt',_,_,noWindow⟩ := ordinary
  have patEq := Option.some.inj (pAt'.symm.trans pAt)
  have argEq := Option.some.inj (aAt'.symm.trans aAt)
  subst pat'
  subst arg'
  have selected := heads_at_index504 all key.headArgument aAt pAt
  cases selected with
  | declared window deep _ _ => exact False.elim (noWindow capture window _ deep)
  | ordinary truth =>
    have sourceEq := compiled_normalized (variables := variables capture m.assignment) compiled
    have whole := eqv_trans truth.1 ⟨sourceEq.2,sourceEq.1⟩
    have matching := same_original_written_and_physical_probes_carry_the_same_old_model_value504
      m.assignment fit.1.1 (variables capture m.assignment) written physical ⟨whole.2,whole.1⟩
    have expected := tagged_equivalent ⟨matching.2,matching.1⟩
      (exact_expression_head_is_semantically_tagged496 goodTag _ _)
    exact distinct (tag_subtype found expected (subtype_refl _))

theorem every_ordinary_only_typed_clash_refutes_the_same_roster_model_head504
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (roster : OriginalRosterCell485 p key.index (key.ordinal,d))
    (known : KnownClash502 s key) (ordinary : OrdinaryOnlySourceSite504 p key d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ ModelHead502 p m d := by
  obtain ⟨pat,arg,code,pAt,aAt,address,compiled,noWindow⟩ := ordinary
  exact an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 roster known
    ⟨pat,arg,code,pAt,aAt,address,compiled,fun _ window _ _ => noWindow ⟨window⟩⟩ m fit

theorem all_original_ordinary_only_clashes_supply_exact_G06_input504
    {p : FullProblem} (s : SourceLedger502 p) :
    G06ConflictInputExact498 s.backed (readClashWithScope504 s (checkOriginalOrdinaryOnly504 p))
      (SelectedClashWithScope504 s (OrdinaryOnlySourceSite504 p)) :=
  an_independently_justified_scope_supplies_the_old_G06_conflict_interface504 s _
    (ordinary_only_source_selection_is_exact_on_the_original_head504 p)
    (fun _ _ roster clash inside m fit => every_ordinary_only_typed_clash_refutes_the_same_roster_model_head504
      roster clash inside m fit)

theorem all_original_ordinary_only_clash_receipts_supply_the_same_G05_mismatch504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat)
    (hit : readClashWithScope504 s (checkOriginalOrdinaryOnly504 p) key token = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  obtain ⟨⟨clash,d,roster,inside⟩,_⟩ :=
    (an_exact_scope_guard_filters_only_the_original_typed_keys504 s _
      (ordinary_only_source_selection_is_exact_on_the_original_head504 p) key token).mp hit
  exact ⟨d,roster,every_ordinary_only_typed_clash_refutes_the_same_roster_model_head504 roster clash inside m fit.1⟩

def ordinaryOnlyG06Envelope504 {p : FullProblem} (s : SourceLedger502 p) :=
  checkG06ConcreteEnvelope499 p s.table (readSourceFrame502 s)
    (readClashWithScope504 s (checkOriginalOrdinaryOnly504 p))

theorem all_checked_ordinary_only_envelope_lanes_keep_the_original_G06_model_meaning504
    {p : FullProblem} (s : SourceLedger502 p) (r : G06Report498) (w : G06FiniteWitness498)
    (accepted : ordinaryOnlyG06Envelope504 s (.inr r) (.inr w) = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m s.allowed r :=
  (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    (independent_source_rows_supply_the_exact_G06_support_table502 s)
    (the_original_frame_list_decoder_has_exact_independent_authority502 s)
    (all_original_ordinary_only_clashes_supply_exact_G06_input504 s)
    r w accepted).2 m fit

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
