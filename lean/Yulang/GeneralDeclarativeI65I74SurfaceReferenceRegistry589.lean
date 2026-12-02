import Yulang.GeneralDeclarativeI65I74SurfaceFileIngress589

/-! The independent SourceContext determines the entire ordered registry,
not merely the selected declaration. No check or trace is used here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open RetainedFull445 (FullProblem)
open InputCoordinates475 (registryAt rawAt)

theorem original_head_is_unique {f : File} {d : Head} {i : Nat} {a b : Pattern}
    (sc : SyntaxScope f) (h : HeadOf f i d a) (h' : HeadOf f i d b) : a = b := by
  cases d with
  | list x => exact h.trans h'.symm
  | named name =>
    obtain ⟨j,⟨tag,atJ⟩,eq⟩ := h
    obtain ⟨k,⟨tag',atK⟩,eq'⟩ := h'
    have same := Coherence576.written_enum_owner_unique sc atJ atK
    exact eq.trans (same ▸ eq'.symm)

theorem original_requirements_are_unique
    {f : File} {d : Impl} {src : Nat} {a b : List GeneralDeclarations.Clause}
    (sc : SyntaxScope f) (h : RequirementsOf f src d a) (h' : RequirementsOf f src d b) :
    a = b := by
  unfold RequirementsOf at h h'
  cases hp : d.prereq with
  | none =>
    rw [hp] at h h'
    exact h.trans h'.symm
  | some cl =>
    rw [hp] at h h'
    obtain ⟨x,atX,ea⟩ := h
    obtain ⟨y,atY,eb⟩ := h'
    have e := Shell578.original_role_owner_unique sc atX atY
    subst y
    exact ea.trans eb.symm

theorem one_source_row_determines_all_declaration_fields
    {f : File} {i : Nat} {d : Impl} {a b : Declaration}
    (sc : SyntaxScope f) (ha : RegistryRow f i d a) (hb : RegistryRow f i d b) : a = b := by
  obtain ⟨aid,⟨j,jrole,arole⟩,⟨head,heads,ah⟩,req,outputs,binders⟩ := ha
  obtain ⟨bid,⟨k,krole,brole⟩,⟨head',heads',bh⟩,req',outputs',binders'⟩ := hb
  have role := Shell578.original_role_owner_unique sc ⟨d.method,jrole⟩ ⟨d.method,krole⟩
  subst k
  have headEq := original_head_is_unique sc heads heads'
  subst head'
  have reqEq := original_requirements_are_unique sc req req'
  cases a
  cases b
  simp_all

theorem same_written_scope_determines_all_ordered_registry_rows
    {f : File} {a b : FullProblem} (sc : SyntaxScope f)
    (ha : WholeRegistry f a) (hb : WholeRegistry f b) :
    registryAt a = registryAt b := by
  apply List.ext_getElem?
  intro j
  cases hj : (registryOrigins f)[j]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp hj
    exact (List.getElem?_eq_none_iff.mpr (ha.1.symm ▸ bound)).trans
      (List.getElem?_eq_none_iff.mpr (hb.1.symm ▸ bound)).symm
  | some x =>
    obtain ⟨d,i⟩ := x
    obtain ⟨ar,atA,ra⟩ := ha.2 j i d hj
    obtain ⟨br,atB,rb⟩ := hb.2 j i d hj
    rw [atA,atB,one_source_row_determines_all_declaration_fields sc ra rb]

theorem same_original_context_keeps_registry_and_root_role
    {f : File} {q : Nat} {c : Call} {a b : FullProblem} (sc : SyntaxScope f)
    (ha : SourceContext f q c a) (hb : SourceContext f q c b) :
    registryAt a = registryAt b ∧ a.root.demand.role = b.root.demand.role := by
  obtain ⟨⟨ar,an,ra,era⟩,_,_,_,_,wholeA,_,_,_⟩ := ha
  obtain ⟨⟨br,bn,rb,erb⟩,_,_,_,_,wholeB,_,_,_⟩ := hb
  have pair : (ar,an) = (br,bn) := (List.cons.inj (ra.symm.trans rb)).1
  have er : ar = br := congrArg Prod.fst pair
  exact ⟨same_written_scope_determines_all_ordered_registry_rows sc wholeA wholeB,
    era.trans ((congrArg key er).trans erb.symm)⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
