import Yulang.GeneralDeclarativeI65I74SurfaceTypedLexicalEntry592
import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578

/-! Lowering recomputes lexical data from written statements; it does not
consume the tape's recorded links. Actual equality of its outputs is
therefore not evidence for the correctness of the supplied link list. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3

theorem prefix_does_not_read_link_field (t : Tape) (ls : List Link) :
    Lower576.lower {t with links := ls} = Lower576.lower t := rfl

theorem static_stage_does_not_read_link_field (t : Tape) (ls : List Link) :
    Lower578.lower {t with links := ls} = Lower578.lower t := rfl

theorem losing_one_actual_link_preserves_both_lowerer_outputs_but_not_exact_source
    {f : File} {q : Nat} {c : Call} {t : Tape} {ls : List Link}
    (a : Link) (before : a ∈ t.links) (after : a ∉ ls)
    (exactTape : ExactTape f q c t) :
    Lower576.lower {t with links := ls} = Lower576.lower t ∧
    Lower578.lower {t with links := ls} = Lower578.lower t ∧
    ¬ ExactTape f q c {t with links := ls} := by
  refine ⟨prefix_does_not_read_link_field _ _,static_stage_does_not_read_link_field _ _,?_⟩
  intro pretend
  exact after ((pretend.allLinks a).mpr ((exactTape.allLinks a).mp before))

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
