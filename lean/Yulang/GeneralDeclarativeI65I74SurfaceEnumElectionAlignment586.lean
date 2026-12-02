import Yulang.GeneralDeclarativeI65I74SurfaceEnumSourceSingleton586
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootSelection585

/-! Full election alignment for any correctly read ordered enum roster.
This is an independent algebraic/checking lemma: it does not produce
the actual roster from Tape, which is the frozen next goal. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

open RecursivePrincipal582.RootRouting584 (registryAddresses registry_role_key_iff_written_role_name electionOfOffer)

def asOffer (x : EnumRootRow) : Nat × Offer := (x.ordinal,x.offer)

private def offerAtAddress (f : File) (idx : Nat) (a : Nat × Nat) : Option (Nat × Offer) :=
  ((registryOrigins f)[a.1]?).map fun (d,_) => (a.1,sourceOffer f (.inl idx) d)

private theorem original_enum_addresses_project_to_source_offers
    {f : File} {q root idx : Nat} {c : Call} {rn : String}
    {p : TypedPrefix} {st : Stage}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (es : ExactStage f q c p st) :
    (registryAddresses root st).filterMap (offerAtAddress f idx) = rootOffers f rn (.inl idx) := by
  let stRead := fun (x : RegistryReceipt × Nat) =>
    if x.1.declaration.role = key root then offerAtAddress f idx (x.2,x.1.source) else none
  let srcRead := fun (x : (Impl × Nat) × Nat) =>
    if x.1.1.roleName = rn then some (x.2,sourceOffer f (.inl idx) x.1.1) else none
  have read : st.registry.zipIdx.map stRead = (registryOrigins f).zipIdx.map srcRead := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
    cases found : st.registry[j]? with
    | none =>
      have bound := List.getElem?_eq_none_iff.mp found
      rw [es.registryLength] at bound
      rw [List.getElem?_eq_none_iff.mpr bound]
      rfl
    | some rg =>
      obtain ⟨d,loc,shape,_,_⟩ := es.exactRegistry j rg found
      have roles := registry_role_key_iff_written_role_name sc rt shape
      change (registryOrigins f)[j]? = some (d,rg.source) at loc
      rw [loc]
      simp only [Option.map_some,stRead,srcRead]
      by_cases h : rg.declaration.role = key root
      · simp [h,roles.mp h,offerAtAddress,loc]
      · have hn : d.roleName ≠ rn := fun e => h (roles.mpr e)
        rw [ite_eq_right h,ite_eq_right hn]
  have joined := congrArg (List.filterMap id) read
  simp only [List.filterMap_map] at joined
  change st.registry.zipIdx.filterMap stRead = (registryOrigins f).zipIdx.filterMap srcRead at joined
  rw [registryAddresses,List.filterMap_filterMap]
  change _ = (registryOrigins f).zipIdx.filterMap srcRead
  rw [←joined]
  congr 1
  funext x
  obtain ⟨rg,j⟩ := x
  by_cases h : rg.declaration.role = key root <;> simp [h,stRead]

theorem all_exact_enum_rows_have_the_ordered_independent_source_offers
    {f : File} {q root : Nat} {c : Call} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {rows : List EnumRootRow}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (es : ExactStage f q c p st)
    (order : rows.map rootAddress = registryAddresses root st)
    (exact : ∀ x ∈ rows, ExactEnumRow f q c root p st v name tag x) :
    rows.map asOffer = rootOffers f rn (.inl v.enumSource) := by
  rw [←original_enum_addresses_project_to_source_offers sc rt es,←order,List.filterMap_map]
  have e : rows.map (offerAtAddress f v.enumSource ∘ rootAddress) = rows.map (fun x => some (asOffer x)) := by
    apply List.map_congr_left
    intro row mem
    obtain ⟨_,d,_,loc,_,_,_,offer,_⟩ := exact row mem
    change (registryOrigins f)[row.ordinal]? = some (d,row.source) at loc
    simp [offerAtAddress,asOffer,rootAddress,loc,offer]
  simpa [List.filterMap_map] using (congrArg (List.filterMap id) e).symm

private def blocked (x : EnumRootRow) : Bool :=
  match x.offer with | .unsettled => true | _ => false

private theorem no_unsettled_is_exactly_all_offers_available (rows : List EnumRootRow) :
    rows.any blocked = false ↔
      ((rows.map asOffer).all fun (_,a) => decide (a ≠ .unsettled)) = true := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    simp only [List.any_cons,List.map_cons,List.all_cons,Bool.or_eq_false_iff,
      Bool.and_eq_true,ih]
    cases state : head.offer <;> simp [asOffer,blocked,state]

theorem election_from_the_exact_enum_roster_agrees_with_independent_selects
    {f : File} {q root : Nat} {c : Call} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {rows : List EnumRootRow}
    (sc : SyntaxScope f) (rt : RootRole f c root rn) (es : ExactStage f q c p st)
    (givenEnum : EnumAt f v.enumSource name tag) (spelling : c.item.value = .variant name tag)
    (order : rows.map rootAddress = registryAddresses root st)
    (exact : ∀ x ∈ rows, ExactEnumRow f q c root p st v name tag x) (sel : Election) :
    electFromEnumRows rows = some sel ↔ Selects f c sel := by
  have eq := all_exact_enum_rows_have_the_ordered_independent_source_offers sc rt es order exact
  have item : sourceItems f c.item.value = [.inl v.enumSource] := by
    rw [spelling]
    exact actual_written_enum_is_the_unique_original_source_item sc givenEnum
  unfold Selects electFromEnumRows
  rw [rt,item]
  change (if rows.any blocked then none else
    match rows.filterMap (fun row => electionOfOffer (asOffer row)) with
    | [selected] => some selected
    | _ => none) = some sel ↔
    ((rootOffers f rn (.inl v.enumSource)).all (fun (_,a) => decide (a ≠ .unsettled))) = true ∧
      (rootOffers f rn (.inl v.enumSource)).filterMap electionOfOffer = [sel]
  rw [←eq,List.filterMap_map,←no_unsettled_is_exactly_all_offers_available]
  change (if rows.any blocked then none else
    match rows.filterMap (fun row => electionOfOffer (asOffer row)) with
    | [selected] => some selected
    | _ => none) = some sel ↔ rows.any blocked = false ∧
        rows.filterMap (fun row => electionOfOffer (asOffer row)) = [sel]
  cases rows.any blocked with
  | true => simp
  | false =>
    cases ls : rows.filterMap (fun row => electionOfOffer (asOffer row)) with
    | nil => simp
    | cons j l => cases l <;> simp

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
