import Yulang.GeneralDeclarativeI65I74G08WholePlainFrameHead518
import Yulang.GeneralDeclarativeI65I74G08ActualWholeRows517

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeHead320 (Equation byMode environment)
open GeneralNominalCenteredHeadMatExpressions (Expr translate value)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open CommonNominalFullCarrier (Equivalent variant)
open GeneralNominalCenteredHeadMatPatternSemantics (variant_congr eqv_trans)
open PlainMerged416 (variantRow416)
open GeneralDeclarativeEntailment320 (Holds)

theorem every_actual_tag_coordinate_has_the_meaning_of_same_authorized_whole_payload518
    {s q w tag} (a : PhysicalTaggedWhole517 s q w tag) (m : I72.Model) (fits : Fits s m)
    (mode : Mode) :
    Equivalent (environment m.assignment mode (byMode a.arg mode))
      (variant tag (environment m.assignment mode (byMode a.payload mode))) := by
  obtain ⟨lo,mid,hi,_⟩ :=
    every_model_of_the_same_source_sees_all_three_tag_rows_and_the_actual_whole_join517 a m fits
  cases mode
  · exact lo
  · exact hi
  · exact mid

theorem original_attached_plain_argument_under_every_fit_matches_its_actual_normalized_head518
    {s q f rows r w} (a : PlainLocalAtFrame518 (s:=s) (q:=q) f rows r w)
    (m : I72.Model) (fits : Fits s m) (mode : Mode) :
    Equivalent
      (environment m.assignment mode (byMode a.read.place.arg mode))
      (value (fun md n => environment m.assignment md (byMode (f.names.input n) md)) mode
        (.variant r.tag (normalizedPlainPayloadCode517 a.read.tree))) := by
  exact eqv_trans
    (every_actual_tag_coordinate_has_the_meaning_of_same_authorized_whole_payload518 a.read.place m fits mode)
    (variant_congr _ (exact_same_frame_slot_interprets_every_plain_binder_at_each_original_mode518 a m mode).symm)

def PlainArgumentModelEvidence518 {s : I72.State} {q : I72.Request}
    (f : GeneralDeclarativeI65.AuthoredBodyFrame393 s.core q) (m : I72.Model)
    (index : Nat) : Prop :=
  ∃ (raw : Pattern) (arg : Capture) (code : Expr),
    f.decl.head[index]? = some raw ∧ q.demand.arguments[index]? = some arg ∧
    translate (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.core.current).constructors
      (GeneralSourceMetadataRows291.interpretation s.core.current.environment.source.snapshot) (normalize raw) =
        some code ∧
    ∀ mode : Mode, Equivalent (environment m.assignment mode (byMode arg mode))
      (value (fun md n => environment m.assignment md (byMode (f.names.input n) md)) mode code)

theorem every_literal_argument_in_the_tape_checks_head_semantics_in_the_same_fitting_model518
    {s q f rows packets i} (t : OriginalPlainArgumentTape518 (s:=s) (q:=q) f rows i packets)
    (m : I72.Model) (fit : Fits s m) (j : Nat) (hit : j < packets.length) :
    PlainArgumentModelEvidence518 f m (i+j) := by
  induction t generalizing j with
  | nil => simp at hit
  | @cons i r w rest atI atFrame tail ih =>
    cases j with
    | zero =>
      rw [Nat.add_zero]
      have original := atFrame.read.actualGroup
      change atFrame.read.declared.head[r.argument]? =
        some (authoredPlainTagTree517 r.tag atFrame.read.tree) at original
      rw [atFrame.declared,atI] at original
      have input := atFrame.read.place.atArgument
      change q.demand.arguments[r.argument]? = some atFrame.read.place.arg at input
      rw [atI] at input
      exact ⟨_,_,_,original,input,translated_normalized_g08_head_is_the_original_tag_and_no_new_constructor517
        _ _ r.tag atFrame.read.tree,
        original_attached_plain_argument_under_every_fit_matches_its_actual_normalized_head518 atFrame m fit⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact ih j (by simpa using hit)

theorem all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
    {s q f rows packets} (h : PlainWholeHead518 (s:=s) (q:=q) f rows packets)
    (m : I72.Model) (fit : Fits s m) :
    ∀ i : Fin q.demand.arguments.length, PlainArgumentModelEvidence518 f m i.val := by
  intro i
  have bound : i.val < packets.length := by rw [h.argumentCount]; exact i.isLt
  simpa only [Nat.zero_add] using every_literal_argument_in_the_tape_checks_head_semantics_in_the_same_fitting_model518
    h.supplied m fit i.val bound

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
