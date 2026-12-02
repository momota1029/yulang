import Yulang.GeneralDeclarativeI65I74SurfaceWhereSeedBytes591
import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578

/-! The actual source-to-S3 path supplies an inventory of byte-backed
where and raw equation seeds, independently of any positive selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1 S1.S2 S1.S2.S3

def StageByteCoverage (f : File) (q : Nat) (c : Call) (p : TypedPrefix) (s : Stage) : Prop :=
  (∀ w, w ∈ s.whereSeeds ↔ OriginalWhereSeed f w) ∧
    (∀ w ∈ s.whereSeeds, WhereSeedBytes f w) ∧
    s.equationSeeds.map (fun a => (a.row,a.ordinal)) = p.equations.zipIdx ∧
    ∀ a ∈ s.equationSeeds, p.equations[a.ordinal]? = some a.row ∧ RawSourceBytes f q c a

theorem executable_stage_outputs_byte_backed_raw_and_where_origins
    (f : File) (q : Nat) (c : Call) (sc : SyntaxScope f) (ca : CallAt f q c) :
    ∃ t p s, Emit574.emit f q = some t ∧ Lower576.lower t = some p ∧
      Lower578.lower t = some s ∧ StageByteCoverage f q c p s := by
  let t := Emit574.emittedTape f q
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p,s,lower,_,shell,h⟩ := Lower578.exact_lower_of_source sc ca ht
  exact ⟨t,p,s,rfl,lower,shell,h.exactWhereSeeds,
    (fun w hw => written_where_seed_exposes_its_clause_and_role_bytes sc ((h.exactWhereSeeds w).mp hw)),
    h.exactEquationOrder,
    (fun a ha => original_raw_equation_has_exact_bytes sc ca (h.exactEquationSources a ha))⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
