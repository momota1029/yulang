import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRoster587
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootWireSupport585

/-! The independently classified ordered root roster supports all
finite wire marks, without assuming a positive election. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (registryAddresses
  registry_role_key_iff_written_role_name original_addresses_project_to_all_visible_source_ordinals)
open RawHandoff578 (atWrittenRoot)

def readEnumMark587 (row : EnumRootRow) : Nat × CandidateMark :=
  (row.ordinal,match row.offer with
    | .applicable _ => .matched
    | .mismatch => .mismatch
    | .unsettled => .blocked)

theorem ordinary_offer_at_original_ordinal_iff587
    {f : File} {ord src : Nat} {role : String} {item : Nat ⊕ Nat} {d : Impl} {o : Offer}
    (loc : LookupImpl f ord src d) (isRole : d.roleName = role) :
    (ord,o) ∈ rootOffers f role item ↔ o = sourceOffer f item d := by
  constructor
  · intro mem
    obtain ⟨⟨⟨a,s⟩,j⟩,atOriginal,out⟩ := List.mem_filterMap.mp mem
    have ra := List.mem_zipIdx_iff_getElem?.mp atOriginal
    by_cases yes : a.roleName = role
    · have h : (j,sourceOffer f item a) = (ord,o) :=
        Option.some.inj (by simpa only [yes,ite_true] using out)
      obtain ⟨rfl,off⟩ := Prod.mk.inj h
      have same : a = d := (Prod.mk.inj (Option.some.inj (ra.symm.trans loc))).1
      subst a
      exact off.symm
    · simp [yes] at out
  · intro eq
    subst o
    exact List.mem_filterMap.mpr
      ⟨((d,src),ord),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [isRole]⟩

theorem all_actual_enum_root_marks_have_independent_meaning
    {f : File} {q root : Nat} {c : Call} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {rows : List EnumRootRow}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (es : ExactStage f q c p st)
    (each : ∀ r ∈ rows, ExactEnumRow f q c root p st v name tag r) :
    ∀ m ∈ rows.map readEnumMark587, RootMarkMeaning f rn (.inl v.enumSource) m.1 m.2 := by
  intro m hm
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hm
  obtain ⟨rg,d,loc,written,src,role,_,offer,_⟩ := each r mem
  obtain ⟨d',written',row,_,_⟩ := es.exactRegistry r.ordinal rg loc
  rw [src] at written'
  have same : d' = d := (Prod.mk.inj (Option.some.inj (written'.symm.trans written))).1
  subst d'
  have rnEq := (registry_role_key_iff_written_role_name sc rt row).mp role
  have reference := fun o => ordinary_offer_at_original_ordinal_iff587
    (item := .inl v.enumSource) (o := o) written rnEq
  cases actual : r.offer with
  | applicable ch =>
    simp only [readEnumMark587,actual,RootMarkMeaning,ListCandidate]
    exact ⟨ch,(reference _).mpr (actual.symm.trans offer)⟩
  | mismatch =>
    simp only [readEnumMark587,actual,RootMarkMeaning,ReadRootSeat,ListCandidate]
    refine ⟨fun h => ?_,?_⟩
    · have impossible := (reference _).mp h
      rw [←offer,actual] at impossible
      contradiction
    · rintro ⟨ch,bad⟩
      have impossible := (reference _).mp bad
      rw [←offer,actual] at impossible
      contradiction
  | unsettled =>
    simp only [readEnumMark587,actual,RootMarkMeaning,ReadRootSeat]
    exact fun absent => absent ((reference _).mpr (actual.symm.trans offer))

theorem actual_enum_root_marks_cover_every_visible_ordinal_in_order
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {rows : List EnumRootRow}
    (es : ExactStage f q c p st)
    (orders : rows.map rootAddress = registryAddresses root st) :
    (rows.map readEnumMark587).map Prod.fst = VisibleOrdinals (atWrittenRoot p st root) (key root) := by
  have eq : (rows.map readEnumMark587).map Prod.fst = (rows.map rootAddress).map Prod.fst := by
    simp only [List.map_map]
    rfl
  rw [eq,orders]
  exact original_addresses_project_to_all_visible_source_ordinals es

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
