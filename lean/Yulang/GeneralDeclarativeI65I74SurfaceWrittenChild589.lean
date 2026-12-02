import Yulang.GeneralDeclarativeI65I74SurfaceWrittenRoster589

/-! Relate the literal where clause and all its original candidate
coordinates without using the staged child chosen by the checker. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open InputCoordinates475 (registryAt rawAt)
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)

def WrittenChildCoordinates (f : File) (d : Impl) (s : Election) (w : SurfaceWire) : Prop :=
  w.childOrdinal = s.childOrdinal ∧
  match s.childOrdinal with
  | none => d.prereq = none ∧ w.childMarks = []
  | some j => ∃ req i child, d.prereq = some req ∧
      LookupImpl f j i child ∧ child.roleName = req.value.roleName ∧
      w.childMarks.map Prod.fst = WrittenOrdinals f req.value.roleName

def ChildRead (p : FullProblem) (root : Declaration) (r : SelectedReport) (w : SurfaceWire) : Prop :=
  match r.child, w.childOrdinal with
  | none, none => root.requirements = [] ∧ w.childMarks = []
  | some (0,clauseSpan,b), some j => ∃ clause childDecl,
      root.requirements = [clause] ∧ clause.id = clauseSpan.startByte ∧
      (registryAt p)[j]? = some childDecl ∧ childDecl.role = clause.role ∧
      childDecl.id = key b.sourceDecl ∧ j = b.registryOrdinal ∧
      w.childMarks.map Prod.fst = VisibleOrdinals p clause.role
  | _, _ => False

theorem physical_child_coordinates_iff_original_written_where
    {f : File} {p : FullProblem} {c : Call} {s : Election} {r : SelectedReport} {w : SurfaceWire}
    {d : Impl} {row : Declaration}
    (sc : SyntaxScope f) (whole : WholeRegistry f p) (report : ExactSelectedReport f c s r.dictionary r)
    (dAt : LookupImpl f s.rootOrdinal r.rootBody.sourceDecl d)
    (rowSpec : RegistryRow f r.rootBody.sourceDecl d row) :
    ChildRead p row r w ↔ WrittenChildCoordinates f d s w := by
  have children := report.2.2.2.2.2.2
  have reqs := rowSpec.2.2.2.1
  cases ch : s.childOrdinal with
  | none =>
    rw [ch] at children
    simp only [ChildRead,WrittenChildCoordinates,ch,children]
    cases cw : w.childOrdinal with
    | some j => simp
    | none =>
      have empties : row.requirements = [] ↔ d.prereq = none := by
        cases atD : d.prereq with
        | none =>
          exact ⟨fun _ => rfl,fun _ => by simpa only [RequirementsOf,atD] using reqs⟩
        | some cl =>
          obtain ⟨_,_,e⟩ := (show ∃ j, DeclRoleAt f j cl.value.roleName ∧
              row.requirements = [⟨cl.span.startByte,key j,[.var (key r.rootBody.sourceDecl)],[]⟩] from
              by simpa only [RequirementsOf,atD] using reqs)
          simp [e]
      simp [empties]
  | some j =>
    rw [ch] at children
    obtain ⟨parent,req,b,source,whereAt,reportChild,body⟩ := children
    have dEq := (lookup_impl_agrees source dAt).1
    subst parent
    obtain ⟨child,childAt,bodyOrdinal,_⟩ := body
    obtain ⟨roleIdx,roleAt,reqAt⟩ := (show ∃ idx, DeclRoleAt f idx req.value.roleName ∧
      row.requirements = [⟨req.span.startByte,key idx,[.var (key r.rootBody.sourceDecl)],[]⟩] by
      simpa only [RequirementsOf,whereAt] using reqs)
    let clause : GeneralDeclarations.Clause :=
      ⟨req.span.startByte,key roleIdx,[.var (key r.rootBody.sourceDecl)],[]⟩
    have clauseEq : row.requirements = [clause] := reqAt
    have visible : VisibleOrdinals p clause.role = WrittenOrdinals f req.value.roleName :=
      complete_visible_ordinals_equal_the_ordered_written_roster sc roleAt whole
    simp only [ChildRead,WrittenChildCoordinates,ch,reportChild]
    obtain ⟨selected,atRow,auth⟩ := whole.2 j b.sourceDecl child childAt
    obtain ⟨idx,roleDecl,field⟩ := auth.2.1
    constructor
    · intro read
      cases tag : w.childOrdinal with
      | none => rw [tag] at read; contradiction
      | some k =>
        rw [tag] at read
        obtain ⟨oldClause,row',only,_,get,oldRole,_,ord,marks⟩ := read
        have eq := (List.cons.inj (only.symm.trans clauseEq)).1
        subst oldClause
        have kj := ord.trans bodyOrdinal
        rw [kj] at get
        have eqRow := Option.some.inj (get.symm.trans atRow)
        subst row'
        change selected.role = key roleIdx at oldRole
        have eqKeys : key idx = key roleIdx := field.symm.trans oldRole
        have eqRole : idx = roleIdx := by unfold key at eqKeys; omega
        subst idx
        have eqName := role_at_same_index_has_same_name ⟨child.method,roleDecl⟩ roleAt
        exact ⟨congrArg some kj,req,b.sourceDecl,child,whereAt,childAt,eqName,marks.trans visible⟩
    · rintro ⟨tag,req',i',child',orig,auth',names,marks⟩
      rw [tag]
      have eq := Option.some.inj (orig.symm.trans whereAt)
      subst req'
      have cp := (lookup_impl_agrees auth' childAt).1
      subst child'
      have rid := Shell578.original_role_owner_unique sc
        (names ▸ (show DeclRoleAt f idx child.roleName from ⟨child.method,roleDecl⟩)) roleAt
      subst idx
      exact ⟨clause,selected,clauseEq,rfl,atRow,field,auth.1,bodyOrdinal.symm,marks.trans visible.symm⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
