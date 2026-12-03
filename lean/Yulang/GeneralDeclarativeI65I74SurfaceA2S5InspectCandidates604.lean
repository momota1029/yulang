import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectEnum604

/-! Supporting per-row and finite-role roster correspondence. This
stays independent of whether the original demand executes a probe. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA1Goal570 (Span Located Head key listKey)
open GeneralDeclarationPatterns (Pattern)
open S5

theorem child_head_decoder_reflects_written_head
    {f : File} {i : Nat} {h : Head} {p : Pattern} {wanted : ExpectedHead}
    (scope : SyntaxScope f) (schema : S3.WrittenHead f i h p) :
    headPattern [p] = some wanted ↔ WrittenExpected f h wanted := by
  cases h with
  | named name =>
    obtain ⟨j,en,rfl⟩ := schema
    obtain ⟨tag,atEnum⟩ := en
    constructor
    · intro out
      simp [headPattern] at out
      exact ⟨j,tag,atEnum,out.symm⟩
    · rintro ⟨o,t,hit,rfl⟩
      have same := authored_enum_names_are_unique_in_their_physical_rows scope atEnum hit
      subst o
      rfl
  | list v =>
    have eq : p = .app listKey [.var (key i)] := schema
    subst p
    simp [headPattern,WrittenExpected,eq_comm (a := ExpectedHead.genericList)]

private theorem one_row_satisfies_the_written_child_attempt
    {f : File} {w : Where} {i j : Nat} {sp : Span} {role : Role}
    {d : Impl} {row : S3.TypedRow} {expected : ExpectedHead}
    (scope : SyntaxScope f) (child : S3.RoleAt f w.role j role)
    (loc : f.rows[i]? = some (⟨sp,.impl d⟩ : Located Stmt))
    (typed : S3.WrittenRow f i sp d row) :
    (row.declaration.role = key j ∧ headPattern row.declaration.head = some expected) ↔
      WrittenAttempt f w ⟨row.source,row.ordinal,expected,false⟩ := by
  obtain ⟨owner,ordinal,_,m,r,h,registered,_,_,code,_,head,schema,_,_⟩ := typed
  have implAt : atStmt f i = some (.impl d) := by simp [atStmt,loc]
  rw [head]
  constructor
  · rintro ⟨roleKey,pattern⟩
    have same : m = j := by
      have raw := code.symm.trans roleKey
      simp [key] at raw
      exact raw
    subst m
    have sameRole := Stmt.role.inj (Option.some.inj (registered.1.symm.trans child.1))
    exact ⟨d,owner.symm ▸ implAt,registered.2.symm.trans ((congrArg Role.name sameRole).trans child.2),
      by rw [owner]; exact ordinal,(child_head_decoder_reflects_written_head scope schema).mp pattern⟩
  · rintro ⟨other,whereImpl,aim,_,writtenHead⟩
    change atStmt f row.source = some (.impl other) at whereImpl
    rw [owner] at whereImpl
    have same := Stmt.impl.inj (Option.some.inj (whereImpl.symm.trans implAt))
    subst other
    have roleSame := two_written_positions_of_same_role_name_agree scope registered.1 child.1
      (registered.2.trans (aim.trans child.2.symm))
    exact ⟨code.trans (congrArg key roleSame),
      (child_head_decoder_reflects_written_head scope schema).mpr writtenHead⟩

theorem child_role_typed_roster_reads_exactly_its_written_ordinary_attempts
    {f : File} {w : Where} {j : Nat} {role : Role} {rows : List S3.TypedRow}
    (scope : SyntaxScope f) (child : S3.RoleAt f w.role j role) (table : S3.ExactTable f rows)
    (i ordinal : Nat) (expected : ExpectedHead) :
    (i,ordinal,expected) ∈ collectChildHeads rows (key j) ↔
      WrittenAttempt f w ⟨i,ordinal,expected,false⟩ := by
  unfold collectChildHeads
  constructor
  · intro mem
    obtain ⟨r,found,emit⟩ := List.mem_filterMap.mp mem
    obtain ⟨a,atRow⟩ := List.mem_iff_getElem?.mp found
    obtain ⟨source,sp,d,loc,_,written⟩ := table.backward a r atRow
    by_cases eligible : r.declaration.role = key j
    · cases hh : headPattern r.declaration.head with
      | none => simp [eligible,hh] at emit
      | some head =>
        have eq : (r.source,r.ordinal,head) = (i,ordinal,expected) := by
          simpa [eligible,hh] using emit
        obtain ⟨rfl,rr⟩ := Prod.mk.inj eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj rr
        exact (one_row_satisfies_the_written_child_attempt scope child loc written).mp ⟨eligible,hh⟩
    · simp [eligible] at emit
  · rintro ⟨d,atImpl,kind,rank,head⟩
    obtain ⟨lr,atLoc,description⟩ := Option.map_eq_some_iff.mp atImpl
    have loc : f.rows[i]? = some (⟨lr.span,.impl d⟩ : Located Stmt) := by cases lr; simp_all
    obtain ⟨row,atTyped,written⟩ := table.forward _ _ _ loc
    have roleAndHead := (one_row_satisfies_the_written_child_attempt scope child loc written).mpr
      ⟨d,written.1.symm ▸ atImpl,kind,by rw [written.2.1,written.1]; rfl,head⟩
    refine List.mem_filterMap.mpr ⟨row,List.mem_of_getElem? atTyped,?_⟩
    have o : row.ordinal = ordinal := written.2.1.trans rank.symm
    simp [roleAndHead.1,roleAndHead.2,written.1,o]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
