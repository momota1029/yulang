import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterGoal586

/-! Alignment lemmas for the frozen future enum stage, not its
executable caller. These compare finite authored child rows to C570's
independent rigid roster at one known original enum. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

def matchedChildOrdinal (x : ChildRow) : Option Nat :=
  if x.mark = .matched then some x.ordinal else none

theorem written_child_matches_are_exactly_the_old_rigid_roster
    {f : File} {idx : Nat} {name tag : String} (original : EnumAt f idx name tag) (role : String) :
    (writtenChildRows f role name).filterMap matchedChildOrdinal = rigidRoster f role idx := by
  unfold rigidRoster
  rw [show atStmt f idx = some (.enum name tag) from original]
  unfold writtenChildRows
  rw [List.filterMap_filterMap]
  congr 1
  funext v
  obtain ⟨⟨d,src⟩,j⟩ := v
  by_cases r : d.roleName = role <;> by_cases h : d.head = .named name <;>
    simp [r,h,matchedChildOrdinal]

theorem child_row_at_a_given_original_ordinal_is_unique
    {f : File} {role name : String} {a b : ChildRow}
    (ha : a ∈ writtenChildRows f role name) (hb : b ∈ writtenChildRows f role name)
    (index : a.ordinal = b.ordinal) : a = b := by
  obtain ⟨⟨⟨d,s⟩,i⟩,atA,retA⟩ := List.mem_filterMap.mp ha
  obtain ⟨⟨⟨e,t⟩,j⟩,atB,retB⟩ := List.mem_filterMap.mp hb
  have locA := List.mem_zipIdx_iff_getElem?.mp atA
  have locB := List.mem_zipIdx_iff_getElem?.mp atB
  by_cases rA : d.roleName = role
  · by_cases rB : e.roleName = role
    · simp [rA] at retA
      simp [rB] at retB
      subst a
      subst b
      change i = j at index
      subst j
      have ⟨eqD,eqS⟩ := Prod.mk.inj (Option.some.inj (locA.symm.trans locB))
      subst e
      subst t
      rfl
    · simp [rB] at retB
  · simp [rA] at retA

theorem written_child_marks_have_independent_rigid_semantics
    {f : File} {idx : Nat} {name tag role : String} (enumAt : EnumAt f idx name tag)
    {a : ChildRow} (mem : a ∈ writtenChildRows f role name) :
    LeafMarkMeaning f role idx a.ordinal a.mark := by
  obtain ⟨⟨⟨d,src⟩,j⟩,_,ret⟩ := List.mem_filterMap.mp mem
  by_cases ofRole : d.roleName = role
  · by_cases yesHead : d.head = .named name
    · simp [ofRole,yesHead] at ret
      subst a
      unfold LeafMarkMeaning RigidCandidate
      rw [←written_child_matches_are_exactly_the_old_rigid_roster enumAt role]
      exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    · simp [ofRole,yesHead] at ret
      subst a
      intro positive
      unfold RigidCandidate at positive
      rw [←written_child_matches_are_exactly_the_old_rigid_roster enumAt role] at positive
      obtain ⟨b,hb,pr⟩ := List.mem_filterMap.mp positive
      by_cases yes : b.mark = .matched
      · have bj : b.ordinal = j := Option.some.inj (by simpa [matchedChildOrdinal,yes] using pr)
        have same := child_row_at_a_given_original_ordinal_is_unique mem hb bj.symm
        have conflict : CandidateMark.mismatch = .matched := (congrArg ChildRow.mark same).trans yes
        contradiction
      · simp [matchedChildOrdinal,yes] at pr
  · simp [ofRole] at ret

theorem registry_has_declared_child_role_iff_literal_name_matches
    {f : File} {idx src : Nat} {name : String} {d : Impl} {rg : RegistryReceipt}
    (sc : SyntaxScope f) (role : DeclRoleAt f idx name)
    (row : RegistryRow f src d rg.declaration) :
    rg.declaration.role = key idx ↔ d.roleName = name := by
  obtain ⟨j,atRole,roleKey⟩ := row.2.1
  obtain ⟨meth,declared⟩ := role
  constructor
  · intro same
    have eq : j = idx := by
      have h := roleKey.symm.trans same
      unfold key at h
      omega
    subst j
    obtain ⟨b1,r1,s1,p1⟩ := atRole
    obtain ⟨b2,r2,s2,p2⟩ := declared
    exact (Statement.role.inj (Option.some.inj (p1.symm.trans p2))).1
  · intro nameEq
    have declared' : DeclRoleAt f j name := ⟨d.method,nameEq ▸ atRole⟩
    have eq := Shell578.original_role_owner_unique sc declared' ⟨meth,declared⟩
    exact roleKey.trans (congrArg key eq)

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
