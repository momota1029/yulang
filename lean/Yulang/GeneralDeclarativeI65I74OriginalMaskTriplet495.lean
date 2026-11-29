import Yulang.GeneralDeclarativeI65I74BackedRawAliasPath495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Ready)
open CommonNominalFullCarrier (Equivalent mask)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open List410 (ExactEscapeWire checkExactEscape exact_escape_refutes_raw_root_K2410)

structure OriginalMaskTripletWire495 where
  lower : AliasLinkedWidthReceipt495
  center : AliasLinkedWidthReceipt495
  upper : AliasLinkedWidthReceipt495
  escape : ExactEscapeWire

def OriginalMaskTripletWire495.forMode : OriginalMaskTripletWire495 → Mode → AliasLinkedWidthReceipt495
  | w,.lower => w.lower
  | w,.actual => w.center
  | w,.upper => w.upper

def originalMaskModeClean495 (p : FullProblem) (a : RawWhereSpan494) (mode : Mode)
    (table : Table) (w : OriginalMaskTripletWire495) : Prop :=
  OriginalAliasLinkedWidth495 p.old a mode table (w.forMode mode) ∧
  a.label ∉ (w.forMode mode).width.fields.map Prod.fst

def checkOriginalMaskModeClean495 (p : FullProblem) (a : RawWhereSpan494) (mode : Mode)
    (table : Table) (w : OriginalMaskTripletWire495) : Bool :=
  checkOriginalAliasLinkedWidth495 p.old a mode table (w.forMode mode) &&
    decide (a.label ∉ (w.forMode mode).width.fields.map Prod.fst)

theorem check_original_mode_clean_exact495 (p : FullProblem) (a : RawWhereSpan494)
    (mode : Mode) (t : Table) (w : OriginalMaskTripletWire495) :
    checkOriginalMaskModeClean495 p a mode t w = true ↔ originalMaskModeClean495 p a mode t w := by
  simp only [checkOriginalMaskModeClean495,originalMaskModeClean495,Bool.and_eq_true,
    check_original_linked_width_read_exact495,decide_eq_true_eq]

def checkOriginalMaskTriplet495 (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493)
    (t : Table) (w : OriginalMaskTripletWire495) : Bool :=
  checkOriginalRawWhereSpan494 p.old a &&
    (checkOriginalRosterTailCandidate493 p (a.names .lower) c &&
    (checkExactEscape p.old.state.core.current.ordinary a.root.lower w.escape &&
     (checkOriginalMaskModeClean495 p a .lower t w &&
     (checkOriginalMaskModeClean495 p a .actual t w && checkOriginalMaskModeClean495 p a .upper t w))))

theorem check_original_mask_triplet_exact495 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) (w : OriginalMaskTripletWire495) :
    checkOriginalMaskTriplet495 p a c t w = true ↔ OriginalRawWhereSpan494 p.old a ∧
      OriginalRosterTailCandidate493 p (a.names .lower) c ∧
      checkExactEscape p.old.state.core.current.ordinary a.root.lower w.escape = true ∧
      ∀ mode, originalMaskModeClean495 p a mode t w := by
  simp only [checkOriginalMaskTriplet495,Bool.and_eq_true,check_original_raw_where_span_exact494,
    checkOriginalRosterTailCandidate493_exact,check_original_mode_clean_exact495]
  exact ⟨fun ⟨r,c,e,l,m,u⟩ => ⟨r,c,e,fun mode => by
      cases mode with | lower => exact l | actual => exact m | upper => exact u⟩,
    fun ⟨r,c,e,all⟩ => ⟨r,c,e,all .lower,all .actual,all .upper⟩⟩

/-- Genuine independently-backed original mode names are enough for
an actual lexical where frame with three correlated inputs. The
output is local geometry/availability and explicitly not an emitted
child or role selection. No source/final permission is inferred. -/
theorem checked_three_backed_names_keep_one_original_where_frame495
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {t : Table} {w : OriginalMaskTripletWire495}
    (attached : Attached p.old.state.core.current.ordinary t)
    (checked : checkOriginalMaskTriplet495 p a c t w = true) (placement : Placement) :
    (¬ RootCycle p.old.state p.old.root) ∧
    ∃ f : AuthoredBodyFrame393 p.old.state.core p.old.root,
      OriginalRosterCell485 p c.index (c.ordinal,f.decl) ∧ f.ordinal = c.ordinal ∧
      f.input = spanTailCapture494 c.binder a.tail ∧
      CommonRoleOutermostResolver.All₂
        (GeneralDeclarativeI65.DeepHead p.old.state.core f.input) p.old.root.demand.arguments f.decl.head ∧
      f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
      frameWhereKids400 f = [spanWhereQuery494 p a] ∧
      Ready (support attached) (spanWhereQuery494 p a).demand ∧
      ∀ (m : I72.Model), Fits p.old.state m → ∀ mode,
        Equivalent (mask [a.label] (m.assignment (byMode a.root mode)).1)
          (m.assignment (byMode a.tail mode)).1 := by
  obtain ⟨raw,⟨_,cell,shape⟩,escape,all⟩ :=
    (check_original_mask_triplet_exact495 p a c t w).mp checked
  have modeReads (mode : Mode) := (check_original_linked_width_read_exact495 p.old a mode t
    (w.forMode mode)).mpr (all mode).1
  have safe : ¬ RootCycle p.old.state p.old.root := by
    rintro ⟨arg,used,cycle⟩
    rw [raw.1] at used
    cases List.mem_singleton.mp used
    exact exact_escape_refutes_raw_root_K2410 escape cycle
  have frame := span_frame_where_keeps_the_three_original_names494 cell shape placement
  refine ⟨safe,spanTailFrame494 cell placement,cell,rfl,rfl,span_tail_head_at_actual_center494 raw shape,
    frame.1,frame.2,?_,?_⟩
  · exact backed_spine_at_the_actual_lower_makes_where_ready495 p a (support attached)
      (linked_width_tail_reads_at_the_original_name495 attached (modeReads .lower))
  · intro m fit mode
    exact (alias_linked_width_mask_name_agrees_exactly_if_unshadowed495 attached (modeReads mode) m fit).mpr
      (all mode).2

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
