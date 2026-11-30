import Yulang.GeneralDeclarativeI65I74G11EnrichedExplicitPostfit525
import Yulang.GeneralDeclarativeI65I74G11EmitFromOriginalFrames525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524
open CandidateTape485
open ResidualScope508

theorem recovered_explicit_root_and_original_where_report_are_exactly_the_rows_to_apply525
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate : Option PreElection485} {children : ReadActualEvents509 p} {r : Checker408.Result}
    (h : ExactExplicitWithWhere525 read gate children r) :
    ∃ (chosen : Seat524) (f : ElectedExplicitFrame525 read chosen),
      let a := sourceExplicitAtlas525 f.source.frame
      let enriched := enrichFullProblem525 p a
      ∃ rows : List (RetainedEquation enriched.old.state),
        ExactG10Winner524 read gate chosen ∧
        rows.map decodeRowWrite509 = r.writes ∧
        ∀ m : I72.Model, FitsFull (appendExactRows509 enriched rows).state m ↔
          FitsFull p.state m ∧ ∀ w ∈ r.writes, PhysicalWriteMeans525 m w := by
  obtain ⟨chosen,f,writes,kids,actual,source,_,rfl⟩ := h
  let a := sourceExplicitAtlas525 f.source.frame
  let enriched := enrichFullProblem525 p a
  obtain ⟨parent,_,parentWrites,_⟩ := compiled_source_has_exact_retained_rows_without_overwriting_any_previous_constraint525
    p f.source.frame f.source.ready.identified writes source
  let oldParent : List (RetainedEquation enriched.old.state) := parent
  let descendants : List (RetainedEquation enriched.old.state) :=
    (originalForestRows509 kids.2).map (embedRetainedBeforeEnrichment525 a)
  let rows : List (RetainedEquation enriched.old.state) := oldParent ++ descendants
  have childWrites : descendants.map decodeRowWrite509 = exactForestWrites508 kids.2 := by
    change List.map decodeRowWrite509 (List.map (embedRetainedBeforeEnrichment525 a) _) = _
    rw [List.map_map,←physical_forest_rows_reencode_the_exact_preorder_writes509]
    rfl
  have report : rows.map decodeRowWrite509 = (explicitResultWithChildren525 f writes kids).writes := by
    change List.map decodeRowWrite509 (oldParent ++ descendants) = writes ++ exactForestWrites508 kids.2
    rw [List.map_append,childWrites]
    exact congrArg (· ++ exactForestWrites508 kids.2) parentWrites
  refine ⟨chosen,f,rows,actual,report,?_⟩
  intro m
  rw [←report]
  exact append_enriched_exact_rows_is_equivalent_to_old_fits_and_their_original_encoded_equalities525 p a rows m

/-- No satisfiability or output target is used during B6 compilation.
Contradictory physical writes cannot become a simultaneous postfit. -/
theorem differently_valued_original_writes_to_one_target_cannot_both_hold_in_a_postfit525
    (m : I72.Model) (a b : Check408.Write) (same : a.target.target = b.target.target)
    (x y : CommonNominalFullCarrier.Ty)
    (ha : actualWriteEquation509 m a = some (a.target.target,x))
    (hb : actualWriteEquation509 m b = some (b.target.target,y))
    (apart : ¬ CommonNominalFullCarrier.Equivalent x y) :
    ¬ (PhysicalWriteMeans525 m a ∧ PhysicalWriteMeans525 m b) := by
  rintro ⟨⟨p,va,ea⟩,⟨q,vb,eb⟩⟩
  have ex : p = x := congrArg Prod.snd (Option.some.inj (va.symm.trans ha))
  have ey : q = y := congrArg Prod.snd (Option.some.inj (vb.symm.trans hb))
  subst p
  subst q
  rw [same] at ea
  exact apart ⟨CommonNominalFullCarrier.subtype_trans ea.2 eb.1,
    CommonNominalFullCarrier.subtype_trans eb.2 ea.1⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
