import Yulang.GeneralDeclarativeI65I74SurfaceEnumChildRosterFacts586

/-! Pairwise exact registry/source alignment implies full ordered
visibility at the written child role, not just matching ordinals. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (registryAddresses)

def childAddress (row : ChildRow) : Nat × Nat := (row.ordinal,row.source)

theorem child_source_roster_projects_to_actual_registry_addresses
    {f : File} {q role : Nat} {c : Call} {childName : String}
    {p : TypedPrefix} {st : Stage} (sc : SyntaxScope f) (es : ExactStage f q c p st)
    (writtenRole : DeclRoleAt f role childName) (enumName : String) :
    (writtenChildRows f childName enumName).map childAddress = registryAddresses role st := by
  let fromFile := fun (x : (Impl × Nat) × Nat) =>
    if x.1.1.roleName = childName then some (x.2,x.1.2) else none
  let fromStage := fun (x : RegistryReceipt × Nat) =>
    if x.1.declaration.role = key role then some (x.2,x.1.source) else none
  have exactTables : (registryOrigins f).zipIdx.map fromFile = st.registry.zipIdx.map fromStage := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
    cases atStage : st.registry[j]? with
    | none =>
      have le := List.getElem?_eq_none_iff.mp atStage
      rw [es.registryLength] at le
      rw [List.getElem?_eq_none_iff.mpr le]
      rfl
    | some reg =>
      obtain ⟨d,read,decl,_,_⟩ := es.exactRegistry j reg atStage
      have named := registry_has_declared_child_role_iff_literal_name_matches sc writtenRole decl
      change (registryOrigins f)[j]? = some (d,reg.source) at read
      rw [read]
      simp only [Option.map_some,fromFile,fromStage]
      by_cases h : reg.declaration.role = key role
      · simp [h,named.mp h]
      · have no : d.roleName ≠ childName := fun e => h (named.mpr e)
        rw [ite_eq_right no,ite_eq_right h]
  have filtered := congrArg (List.filterMap id) exactTables
  simp only [List.filterMap_map] at filtered
  change (registryOrigins f).zipIdx.filterMap fromFile = st.registry.zipIdx.filterMap fromStage at filtered
  unfold writtenChildRows registryAddresses
  rw [List.map_filterMap]
  change _ = st.registry.zipIdx.filterMap fromStage
  rw [←filtered]
  congr 1
  funext x
  obtain ⟨⟨d,src⟩,j⟩ := x
  by_cases h : d.roleName = childName <;> simp [h,fromFile,childAddress]

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
