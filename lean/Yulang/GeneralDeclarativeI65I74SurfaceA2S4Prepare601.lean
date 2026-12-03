import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Execute601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Handoff600

/-! An input to the next stage, not a resolved Packet. The least item is
computed, while the joint symbolic scheme stays available independently. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (itemType)
open S1 S1.File596 S1.Frame597
open CommonNominalFullCarrier (Equivalent Subtype subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)

structure Prepared where
  origins : LexicalTransfer
  declarations : List S3.TypedRow
  scheme : Scheme
  leastModel : Assignment

def prepareOriginal (b : ByteArray) (q : Nat) : Option Prepared := do
  let origins ← recoverLexicalTransfer b
  let declarations ← S3.lowerOriginal b
  let scheme ← lowerOriginal b q
  let leastModel ← solveAssignment scheme bottomParams
  return ⟨origins,declarations,scheme,leastModel⟩

structure ExactPreparation (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) : Prop where
  fromSource : p.origins.file = f ∧ verifyFramedCst b p.origins.owners p.origins.children = some f
  declarations : S3.ExactTable f p.declarations
  scheme : ExactScheme f q c p.scheme
  fitted : GeneralDeclarativeHead320.Models (raw p.scheme) p.leastModel
  canonical : Equivalent (p.leastModel (itemType q)).1 (leastItem p.scheme.item)
  least : ∀ m, GeneralDeclarativeHead320.Models (raw p.scheme) m →
    Subtype (p.leastModel (itemType q)).1 (m (itemType q)).1

theorem one_original_input_prepares_all_four_stages_without_selection
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    ∃ p, prepareOriginal b q = some p ∧ ExactPreparation b f q c p := by
  obtain ⟨t,transfer,source,verified,_⟩ := scoped_s1_source_transfer_holds b f auth
  obtain ⟨rs,table,tableExact⟩ := S3.unchanged_scoped_s3_original_declaration_lowering_holds b f auth
  obtain ⟨s,scheme,exactS⟩ := unchanged_scoped_S4_correlated_scheme_holds b f q c auth call
  obtain ⟨m,model,same,fit⟩ := actual_solver_produces_an_entire_correlated_nominal_model exactS bottomParams
  refine ⟨⟨t,rs,s,m⟩,by simp [prepareOriginal,transfer,table,scheme,model],
    ⟨⟨source,verified⟩,tableExact,exactS,fit,eqv_trans (same (itemType q)).1 exactS.canonical,?_⟩⟩
  intro e fitE
  exact subtype_trans (same (itemType q)).1.1 (exactS.least e fitE)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
