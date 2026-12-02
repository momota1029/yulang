import Yulang.GeneralDeclarativeI65I74SurfaceReferenceTransport589

/-! Forget the proof representation of the problem and compute ordered
candidate coordinates directly from the original source declarations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open InputCoordinates475 (registryAt)
open RetainedFull445 (FullProblem)

def WrittenOrdinals (f : File) (name : String) : List Nat :=
  (registryOrigins f).zipIdx.filterMap fun ((d,_),j) => if d.roleName = name then some j else none

theorem role_at_same_index_has_same_name
    {f : File} {j : Nat} {name name' : String}
    (a : DeclRoleAt f j name) (b : DeclRoleAt f j name') : name = name' := by
  obtain ⟨meth,bind,recv,mem,ha⟩ := a
  obtain ⟨meth',bind',recv',mem',hb⟩ := b
  have eq := Option.some.inj (ha.symm.trans hb)
  cases eq
  rfl

theorem physical_role_test_is_written_role_name_test
    {f : File} {i j : Nat} {name : String} {d : Impl} {row : GeneralDeclarations.Declaration}
    (sc : SyntaxScope f) (owner : DeclRoleAt f j name) (h : RegistryRow f i d row) :
    row.role = key j ↔ d.roleName = name := by
  obtain ⟨_,⟨r,atR,eq⟩,_⟩ := h
  constructor
  · rw [eq]
    intro equal
    have jk : r = j := by unfold key at equal; omega
    subst r
    exact role_at_same_index_has_same_name ⟨d.method,atR⟩ owner
  · intro eqName
    have ij := Shell578.original_role_owner_unique sc (eqName ▸ (show DeclRoleAt f r d.roleName from
      ⟨d.method,atR⟩)) owner
    rw [eq,ij]

theorem complete_visible_ordinals_equal_the_ordered_written_roster
    {f : File} {p : FullProblem} {j : Nat} {roleName : String}
    (sc : SyntaxScope f) (hd : DeclRoleAt f j roleName) (whole : WholeRegistry f p) :
    VisibleOrdinals p (key j) = WrittenOrdinals f roleName := by
  let roleTest : GeneralDeclarations.Declaration × Nat → Option Nat :=
    fun (x,k) => if x.role = key j then some k else none
  let writtenTest : (Impl × Nat) × Nat → Option Nat :=
    fun ((x,_),k) => if x.roleName = roleName then some k else none
  change (registryAt p).zipIdx.filterMap roleTest = (registryOrigins f).zipIdx.filterMap writtenTest
  have matchFlags : ((registryAt p).zipIdx.map roleTest) =
      ((registryOrigins f).zipIdx.map writtenTest) := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add,Option.map_map]
    cases e : (registryOrigins f)[k]? with
    | none =>
      have bound := List.getElem?_eq_none_iff.mp e
      have missing : (registryAt p)[k]? = none :=
        List.getElem?_eq_none_iff.mpr (whole.1.symm ▸ bound)
      simp [missing]
    | some xy =>
      obtain ⟨d,i⟩ := xy
      obtain ⟨row,atRow,auth⟩ := whole.2 k i d e
      simp [atRow,roleTest,writtenTest,physical_role_test_is_written_role_name_test sc hd auth]
  simpa only [List.filterMap_map,Function.comp_def,id_eq] using
    congrArg (fun l : List (Option Nat) => l.filterMap id) matchFlags

theorem root_role_has_a_written_declaration
    {f : File} {c : Call} {j : Nat} {name : String} (h : RootRole f c j name) :
    DeclRoleAt f j name := by
  have mem : (j,name) ∈ methodRoles f c := by
    change methodRoles f c = [(j,name)] at h
    rw [h]
    simp
  obtain ⟨⟨i,n,m⟩,hr,select⟩ := List.mem_filterMap.mp mem
  change (if m = c.method then some (i,n) else none) = some (j,name) at select
  by_cases matchName : m = c.method
  · simp only [matchName,ite_true] at select
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj select)
    obtain ⟨⟨s,k⟩,row,data⟩ := List.mem_filterMap.mp hr
    cases st : s.value <;> simp [st] at data
    next nm binder recv meth sig =>
      obtain ⟨rfl,rfl,rfl⟩ := data
      have src := List.mem_zipIdx_iff_getElem?.mp row
      exact ⟨meth,binder,recv,sig,by simp [atStmt,src,st]⟩
  · simp [matchName] at select

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
