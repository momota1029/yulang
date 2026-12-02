import Yulang.GeneralDeclarativeI65I74SurfaceLexicalUniqueRoles592
import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576

/-! The nominal head link of the selected child and the lexical self
links of a recursive receiver each refer to written declarations.
Neither is a solved type-graph edge. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2

theorem actual_named_impl_head_has_the_single_enum_owner
    {f : File} {q i j : Nat} {c : Call} {d : Impl} {t : Tape} {name tag : String}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (atD : ImplAt f i d)
    (head : d.head = .named name) (atEnum : EnumAt f j name tag) :
    linksTo t i .rigidHead = [j] := by
  apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .rigidHead)
  intro k
  rw [rigid_head_fiber_iff tape atD]
  constructor
  · rintro ⟨n,shape,b,atK⟩
    have eq := Head.named.inj (shape.symm.trans head)
    subst n
    exact Coherence576.written_enum_owner_unique sc atK atEnum
  · intro eq
    subst k
    exact ⟨name,head,tag,atEnum⟩

theorem actual_recursive_binder_retains_exactly_its_own_self_links
    {f : File} {q i : Nat} {c : Call} {d : RecBinder} {t : Tape}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (atD : RecAt f i d) :
    linksTo t i .selfCallee = [i] ∧ linksTo t i .selfArgument = [i] := by
  obtain ⟨s,loc,tag⟩ := Raw576.original_get_row atD
  have mem : (s,i) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  have written := List.all_eq_true.mp sc.1.1.2 (s,i) mem
  change Binds f i s.value = true at written
  simp only [tag,Binds,Bool.and_eq_true_iff,bne_iff_ne,beq_iff_eq] at written
  refine ⟨?_,?_⟩
  · apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .selfCallee)
    intro j
    rw [self_callee_fiber_iff tape atD]
    exact ⟨And.right,fun e => ⟨written.1.2,e⟩⟩
  · apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .selfArgument)
    intro j
    rw [self_argument_fiber_iff tape atD]
    exact ⟨And.right,fun e => ⟨written.2,e⟩⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
