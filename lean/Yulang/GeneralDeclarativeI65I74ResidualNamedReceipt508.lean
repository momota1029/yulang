import Yulang.GeneralDeclarativeI65I74ResidualEnvelope508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeRecordSpine330 (Spine Terminal)
open GeneralDeclarativeCompoundSources338 (Anchored)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open GeneralDeclarativeOrderedRecord326 (order)
open CommonRoleCanonicalRows (Row capture)

theorem terminal_original_path_refines_the_same_old_spine508 {p : FullProblem}
    {s : SourceLedger502 p} {n : Nat} {rows : Row Expr} {ending : Expr}
    (seen : AuthoredEndpoint508 s n rows ending) (endingIsTerminal : Terminal ending) :
    Spine (restriction s.backed) n rows ending := by
  induction seen with
  | known h => exact h
  | front _ notTerminal => exact False.elim (notTerminal endingIsTerminal)
  | through anchor _ ih =>
    obtain ⟨owner,alias,row⟩ := anchor
    exact .prefixed alias row (ih endingIsTerminal)

def checkRowRhs508 {p : FullProblem} (s : SourceLedger502 p) (n : Nat) (row : SourceRowRef508)
    (wanted : Expr) : Bool :=
  (readAnchoredRhs508 s n row).any (fun rhs => eqExpr rhs wanted)

theorem there_is_a_receipt_iff_the_exact_rhs_is_origin_backed508 {p : FullProblem}
    (s : SourceLedger502 p) (n : Nat) (rhs : Expr) :
    (∃ w, checkRowRhs508 s n w rhs = true) ↔ Anchored (restriction s.backed) n rhs := by
  constructor
  · rintro ⟨w,passed⟩
    cases found : readAnchoredRhs508 s n w with
    | none => simp [checkRowRhs508,found] at passed
    | some e =>
      have eq : e = rhs := (eq_expr e rhs).mp (by simpa [checkRowRhs508,found] using passed)
      subst rhs
      exact backed_rhs_receipt_uses_actual_physical_authority508 s n w e found
  · intro real
    obtain ⟨w,found⟩ := every_actual_anchored_rhs_has_a_backed_physical_receipt508 s n rhs real
    exact ⟨w,by simpa [checkRowRhs508,found] using (eq_expr rhs rhs).mpr rfl⟩

private def modeMatches508 (lo hi : EndpointShape508) (mode : Mode)
    (rows : Row Expr) (ending : Expr) : Bool :=
  match mode with
  | .lower => eqExpr (withTail rows ending) (withTail lo.rows lo.ending)
  | .actual => true
  | .upper => eqExpr (withTail rows ending) (withTail hi.rows hi.ending)

/-- Compare both the physical prefix length and literal RHS, so a
longer inline row cannot pass by representing the same expression. -/
def checkNamedModeEndpoint508 (lo hi : EndpointShape508) (mode : Mode)
    (rows : Row Expr) (ending : Expr) : Bool :=
  modeMatches508 lo hi mode rows ending &&
    (match mode with
    | .lower => decide (rows.length = lo.rows.length)
    | .actual => true
    | .upper => decide (rows.length = hi.rows.length))

private theorem sameParts508 (xs ys : Row Expr) (x y : Expr)
    (len : xs.length = ys.length) (code : withTail xs x = withTail ys y) :
    xs = ys ∧ x = y := by
  have h := any_authored_physical_prefix_has_its_exact_length_cut508 xs x
  rw [len,code,any_authored_physical_prefix_has_its_exact_length_cut508] at h
  exact Prod.mk.inj (Option.some.inj h).symm

theorem named_mode_endpoint_checks_the_exact_raw_tuple508
    (lo hi : EndpointShape508) (mode : Mode) (rows : Row Expr) (ending : Expr) :
    checkNamedModeEndpoint508 lo hi mode rows ending = true ↔
      (match mode with
      | .lower => rows = lo.rows ∧ ending = lo.ending
      | .actual => True
      | .upper => rows = hi.rows ∧ ending = hi.ending) := by
  cases mode with
  | actual => simp [checkNamedModeEndpoint508,modeMatches508]
  | lower =>
    simp only [checkNamedModeEndpoint508,modeMatches508,Bool.and_eq_true,eq_expr,decide_eq_true_eq]
    exact ⟨fun h => sameParts508 _ _ _ _ h.2 h.1,fun ⟨a,b⟩ => ⟨a ▸ b ▸ rfl,congrArg List.length a⟩⟩
  | upper =>
    simp only [checkNamedModeEndpoint508,modeMatches508,Bool.and_eq_true,eq_expr,decide_eq_true_eq]
    exact ⟨fun h => sameParts508 _ _ _ _ h.2 h.1,fun ⟨a,b⟩ => ⟨a ▸ b ▸ rfl,congrArg List.length a⟩⟩

structure NamedModeReceipt508 where
  observed : EndpointPath508
  splitRow : SourceRowRef508
  childRow : SourceRowRef508

def checkNamedMode508 {p : FullProblem} (s : SourceLedger502 p)
    (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (mode : Mode)
    (w : NamedModeReceipt508) : Bool :=
  let original := byMode a.input mode
  let named := byMode (a.frame.names.input a.binder) mode
  match readEndpointPath508 s original w.observed with
  | none => false
  | some (rows,ending) =>
    match order (CommonRoleCanonicalRows.normalize rows) a.labels with
    | none => false
    | some selected =>
      genuineTerminal508 ending &&
        (checkNamedModeEndpoint508 lo hi mode rows ending &&
          (checkRowRhs508 s original w.splitRow (withTail selected (.variable named)) &&
           checkRowRhs508 s named w.childRow (withTail (capture a.labels rows) ending)))

theorem named_mode_receipts_are_exactly_original_named_subtractions508 {p : FullProblem}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) (mode : Mode) :
    (∃ w, checkNamedMode508 s a lo hi mode w = true) ↔
      ∃ rows ending selected,
        (match mode with
          | .lower => rows = lo.rows ∧ ending = lo.ending
          | .actual => True
          | .upper => rows = hi.rows ∧ ending = hi.ending) ∧
        Spine (restriction s.backed) (byMode a.input mode) rows ending ∧
        order (CommonRoleCanonicalRows.normalize rows) a.labels = some selected ∧
        Anchored (restriction s.backed) (byMode a.input mode)
          (withTail selected (.variable (byMode (a.frame.names.input a.binder) mode))) ∧
        Anchored (restriction s.backed) (byMode (a.frame.names.input a.binder) mode)
          (withTail (capture a.labels rows) ending) := by
  constructor
  · rintro ⟨w,run⟩
    cases ep : readEndpointPath508 s (byMode a.input mode) w.observed with
    | none => simp [checkNamedMode508,ep] at run
    | some pair =>
      rcases pair with ⟨rows,ending⟩
      cases ord : order (CommonRoleCanonicalRows.normalize rows) a.labels with
      | none => simp [checkNamedMode508,ep,ord] at run
      | some selected =>
        simp only [checkNamedMode508,ep,ord,Bool.and_eq_true] at run
        obtain ⟨term,shape,split,residual⟩ := run
        exact ⟨rows,ending,selected,(named_mode_endpoint_checks_the_exact_raw_tuple508 ..).mp shape,
          terminal_original_path_refines_the_same_old_spine508
            (replayed_endpoint_path_checks_the_exact_only_authored_route508 s (byMode a.input mode) w.observed rows ending ep)
            ((terminal_bit_never_turns_an_open_rhs_into_a_terminal508 ending).mp term),ord,
          (there_is_a_receipt_iff_the_exact_rhs_is_origin_backed508 ..).mp ⟨w.splitRow,split⟩,
          (there_is_a_receipt_iff_the_exact_rhs_is_origin_backed508 ..).mp ⟨w.childRow,residual⟩⟩
  · rintro ⟨rows,ending,selected,shape,src,ord,split,residual⟩
    obtain ⟨w,ep⟩ := each_old_closed_spine_constructor_supplies_a_real_wire508 s src
    obtain ⟨sw,checked⟩ := (there_is_a_receipt_iff_the_exact_rhs_is_origin_backed508 ..).mpr split
    obtain ⟨rw,ok⟩ := (there_is_a_receipt_iff_the_exact_rhs_is_origin_backed508 ..).mpr residual
    exact ⟨⟨w,sw,rw⟩,by
      simp [checkNamedMode508,ep,ord,checked,ok,
        (named_mode_endpoint_checks_the_exact_raw_tuple508 lo hi mode rows ending).mpr shape,
        (terminal_bit_never_turns_an_open_rhs_into_a_terminal508 ending).mpr
          (GeneralDeclarativeRecordSpine330.ends src)]⟩

structure NamedPaths508 where
  lower : NamedModeReceipt508
  actual : NamedModeReceipt508
  upper : NamedModeReceipt508

def checkNamedPaths508 {p : FullProblem} (s : SourceLedger502 p) (a : OriginalResidualSite508 p)
    (lo hi : EndpointShape508) (w : NamedPaths508) : Bool :=
  checkNamedMode508 s a lo hi .lower w.lower &&
    (checkNamedMode508 s a lo hi .actual w.actual && checkNamedMode508 s a lo hi .upper w.upper)

theorem the_three_named_split_receipts_check_the_original_residual_name508 {p : FullProblem}
    (s : SourceLedger502 p) (a : OriginalResidualSite508 p) (lo hi : EndpointShape508) :
    (∃ w, checkNamedPaths508 s a lo hi w = true) ↔ OriginalNamedSubtraction508 s a lo hi := by
  constructor
  · rintro ⟨w,h⟩ mode
    simp only [checkNamedPaths508,Bool.and_eq_true] at h
    cases mode with
    | lower => exact (named_mode_receipts_are_exactly_original_named_subtractions508 ..).mp ⟨w.lower,h.1⟩
    | actual => exact (named_mode_receipts_are_exactly_original_named_subtractions508 ..).mp ⟨w.actual,h.2.1⟩
    | upper => exact (named_mode_receipts_are_exactly_original_named_subtractions508 ..).mp ⟨w.upper,h.2.2⟩
  · intro h
    obtain ⟨lw,l⟩ := (named_mode_receipts_are_exactly_original_named_subtractions508 s a lo hi .lower).mpr (h .lower)
    obtain ⟨aw,d⟩ := (named_mode_receipts_are_exactly_original_named_subtractions508 s a lo hi .actual).mpr (h .actual)
    obtain ⟨uw,u⟩ := (named_mode_receipts_are_exactly_original_named_subtractions508 s a lo hi .upper).mpr (h .upper)
    exact ⟨⟨lw,aw,uw⟩,by simp [checkNamedPaths508,l,d,u]⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
