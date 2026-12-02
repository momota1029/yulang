import Yulang.GeneralDeclarativeI65I74SurfaceChoiceFromWrittenOffers592
import Yulang.GeneralDeclarativeI65I74SurfaceNominalAndSelfLinks592
import Yulang.GeneralDeclarativeI65I74SurfaceEnumSelectedBody587

/-! A selected literal where connects the parent's own binder, the
declared role used by the leaf, and that leaf's written enum head.
Mere existence of a static where does not provide these witnesses. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3 S2.S3.NominalWhere579.Snapshot581.EnumRoster586

def SelectedChildLinks (t : Tape) (st : Stage) (r : SelectedReport) (a : ItemOrigin) : Prop :=
  match r.child with
  | none => linksTo t r.rootBody.sourceDecl .whereRole = [] ∧
      linksTo t r.rootBody.sourceDecl .whereBinder = []
  | some (idx,span,b) =>
    idx = 0 ∧ ∃ ws i name tag,
      a = .writtenEnum i name tag ∧ ws ∈ st.whereSeeds ∧
      ws.registryOrdinal = r.rootBody.registryOrdinal ∧ ws.source = r.rootBody.sourceDecl ∧
      ws.clauseSpan = span ∧ linksTo t r.rootBody.sourceDecl .whereRole = [ws.childRoleSource] ∧
      linksTo t r.rootBody.sourceDecl .whereBinder = [r.rootBody.sourceDecl] ∧
      linksTo t b.sourceDecl .implRole = [ws.childRoleSource] ∧ linksTo t b.sourceDecl .rigidHead = [i]

theorem written_enum_origin_names_the_actual_enum
    {f : File} {q i : Nat} {c : Call} {name tag : String}
    (typed : WrittenItem f q c (.writtenEnum i name tag)) : EnumAt f i name tag := by
  cases shape : c.item.value with
  | recCall n a => simp only [WrittenItem,shape] at typed
  | variant n lab =>
    have data : n = name ∧ lab = tag ∧ EnumAt f i n lab ∧
        SourceItem f (.variant n lab) (.inl i) := by
      simpa only [WrittenItem,shape] using typed
    exact data.1 ▸ data.2.1 ▸ data.2.2.1

theorem exact_elected_child_links_are_for_that_where_and_that_enum
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {st : Stage}
    {s : Election} {d : Impl} {r : SelectedReport} {a : ItemOrigin}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (stage : ExactStage f q c p st)
    (rootAt : LookupImpl f s.rootOrdinal r.rootBody.sourceDecl d)
    (report : ExactSelectedReport f c s r.dictionary r)
    (writtenItem : WrittenItem f q c a)
    (offer : sourceOffer f (taggedOwnerOf a) d = .applicable s.childOrdinal) :
    SelectedChildLinks t st r a := by
  have origin := report.2.2.2.2.2.1
  have rootOrdinal := origin.choose_spec.2.1
  have child := report.2.2.2.2.2.2
  have implAt := registry_lookup_reads_actual_impl rootAt
  cases choice : s.childOrdinal with
  | none =>
    rw [choice] at offer child
    have no : d.prereq = none := by
      cases a with
      | writtenEnum _ _ _ => exact original_applicable_offer_has_just_its_actual_where offer
      | earlierReturn _ _ _ _ => exact (a_recursive_item_offer_cannot_have_a_selected_child offer).1
    rw [SelectedChildLinks,child]
    exact where_free_impl_has_no_where_link_at_either_site tape implAt no
  | some j =>
    rw [choice] at offer child
    cases a with
    | earlierReturn i fn param arg =>
      have no := (a_recursive_item_offer_cannot_have_a_selected_child offer).2
      cases no
    | writtenEnum i name tag =>
      obtain ⟨parent,cl,body,atParent,hasCl,eqReport,leafCert⟩ := child
      have eq := (Prod.mk.inj (Option.some.inj (atParent.symm.trans rootAt))).1
      subst parent
      obtain ⟨maybeCl,chosenCl,rigid⟩ := original_applicable_offer_has_just_its_actual_where offer
      have same := Option.some.inj (chosenCl.symm.trans hasCl)
      subst maybeCl
      have en := written_enum_origin_names_the_actual_enum writtenItem
      have included : j ∈ rigidRoster f cl.value.roleName i := by simp [rigid]
      obtain ⟨leafOwner,leaf,loc,roleName,head⟩ := an_actual_rigid_child_has_an_original_impl en included
      obtain ⟨bImpl,bLoc,_,_⟩ := leafCert
      obtain ⟨implSame,ownerSame⟩ := Prod.mk.inj (Option.some.inj (loc.symm.trans bLoc))
      subst bImpl
      obtain ⟨shape,k,roleSource⟩ := Registry578.literal_child_total sc rootAt hasCl
      have namedRole := Registry578.child_owner_sound roleSource
      let ws : WhereSeed := ⟨s.rootOrdinal,r.rootBody.sourceDecl,cl.span,k,key r.rootBody.sourceDecl⟩
      have writtenWhere : OriginalWhereSeed f ws :=
        ⟨d,cl,rootAt,hasCl,rfl,namedRole,shape,rfl⟩
      have stageHas := (stage.exactWhereSeeds ws).mpr writtenWhere
      obtain ⟨k',implRole⟩ := Registry578.role_owner_of_binds sc bLoc
      have atRole := Registry578.role_owner_sound implRole
      have sameRole := Shell578.original_role_owner_unique sc
        (show DeclRoleAt f k' cl.value.roleName from ⟨leaf.method,roleName ▸ atRole⟩) namedRole
      subst k'
      rw [SelectedChildLinks,eqReport]
      exact ⟨rfl,ws,i,name,tag,rfl,stageHas,rootOrdinal.symm,rfl,rfl,
        written_where_role_is_the_only_target sc tape implAt hasCl namedRole,
        actual_where_binds_at_its_own_impl_owner tape implAt hasCl shape,
        written_impl_role_is_the_only_target sc tape (registry_lookup_reads_actual_impl bLoc) atRole,
        actual_named_impl_head_has_the_single_enum_owner sc tape (registry_lookup_reads_actual_impl bLoc) head en⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
