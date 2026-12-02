import Yulang.GeneralDeclarativeI65I74SurfaceEnumSelectedBody587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumChildAddressAlignment586
import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootMarks587

/-! The selected literal child supplies the exact ordered mark packet
with independent per-row meaning and stage visibility. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (original_addresses_project_to_all_visible_source_ordinals)
open RawHandoff578 (atWrittenRoot)

def findElectedEnumRow587 (rows : List EnumRootRow) (sel : Election) : Option EnumRootRow :=
  rows.find? fun row => decide (row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable sel.childOrdinal)

theorem findElectedEnumRow587_exact
    {rows : List EnumRootRow} {sel : Election} (elected : electFromEnumRows rows = some sel) :
    ∃ row, findElectedEnumRow587 rows sel = some row ∧ row ∈ rows ∧
      row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable sel.childOrdinal := by
  obtain ⟨w,mem,idx,offer⟩ := elected_enum_has_an_applicable_original_row elected
  cases found : findElectedEnumRow587 rows sel with
  | none =>
    have impossible := List.find?_eq_none.mp found w mem
    simp [idx,offer] at impossible
  | some row =>
    exact ⟨row,rfl,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩

def enumChildMark587 (r : ChildRow) : Nat × CandidateMark := (r.ordinal,r.mark)

theorem selected_enum_child_carries_every_literal_role_mark
    {f : File} {q root j : Nat} {c : Call} {name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {row : EnumRootRow}
    (sc : SyntaxScope f) (es : ExactStage f q c p st) (enumAt : EnumAt f v.enumSource name tag)
    (rowExact : ExactEnumRow f q c root p st v name tag row)
    (offer : row.offer = .applicable (some j)) :
    ∃ rg d cl b childRole,
      st.registry[row.ordinal]? = some rg ∧ LookupImpl f row.ordinal row.source d ∧
      rg.source = row.source ∧ rg.declaration.role = key root ∧ rg.whereClause = some cl ∧
      d.prereq = some cl ∧ row.child = some b ∧
      rg.declaration.requirements = [⟨cl.span.startByte,key childRole,[.var (key row.source)],[]⟩] ∧
      DeclRoleAt f childRole cl.value.roleName ∧
      (b.rows.map enumChildMark587).map Prod.fst = VisibleOrdinals (atWrittenRoot p st root) (key childRole) ∧
      (∀ m ∈ b.rows.map enumChildMark587,
        LeafMarkMeaning f cl.value.roleName v.enumSource m.1 m.2) ∧
      ∃ leaf leafDecl leafSrc,
        LookupImpl f j leafSrc leaf ∧ st.registry[j]? = some leafDecl ∧ leafDecl.source = leafSrc ∧
        leafDecl.declaration.id = key leafSrc ∧ leafDecl.declaration.role = key childRole := by
  obtain ⟨rg,d,loc,atD,src,role,_,srcOffer,link⟩ := rowExact
  have h := original_applicable_offer_has_just_its_actual_where (srcOffer.symm.trans offer)
  obtain ⟨cl,wh,rigid⟩ := h
  obtain ⟨d',atD',decl,_,clause⟩ := es.exactRegistry row.ordinal rg loc
  rw [src] at atD' decl
  have eq : d' = d := (Prod.mk.inj (Option.some.inj (atD'.symm.trans atD))).1
  subst d'
  have hasClause := clause.trans wh
  have req := decl.2.2.2.1
  unfold RequirementsOf at req
  rw [wh] at req
  obtain ⟨childRole,atRole,exactReq⟩ := req
  rw [wh] at link
  cases got : row.child with
  | none => simp [got] at link
  | some b =>
    rw [got] at link
    have order := link.2.2.2.2.2.2
    have childKeys : (b.rows.map enumChildMark587).map Prod.fst =
        VisibleOrdinals (atWrittenRoot p st root) (key childRole) := by
      have eq : (b.rows.map enumChildMark587).map Prod.fst = (b.rows.map childAddress).map Prod.fst := by
        simp only [List.map_map]
        rfl
      rw [eq,order,child_source_roster_projects_to_actual_registry_addresses sc es atRole name]
      exact original_addresses_project_to_all_visible_source_ordinals es
    have marks : ∀ m ∈ b.rows.map enumChildMark587,
        LeafMarkMeaning f cl.value.roleName v.enumSource m.1 m.2 := by
      intro m hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      rw [order] at hr
      exact written_child_marks_have_independent_rigid_semantics enumAt hr
    obtain ⟨leafSrc,leaf,leafLoc,childName,_⟩ := an_actual_rigid_child_has_an_original_impl enumAt
      (rigid.symm ▸ (List.mem_cons_self : j ∈ [j]))
    obtain ⟨leafDecl,found,leafKey,fromLeaf,_,_⟩ := Boundary577.original_ordinal_is_covered es leafLoc
    have leafRole := (registry_has_declared_child_role_iff_literal_name_matches sc atRole fromLeaf).mpr childName
    exact ⟨rg,d,cl,b,childRole,loc,atD,src,role,hasClause,wh,rfl,exactReq,
      atRole,childKeys,marks,leaf,leafDecl,leafSrc,leafLoc,found,leafKey,fromLeaf.1,leafRole⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
