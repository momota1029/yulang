import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereComplete580
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOperand579
import Yulang.GeneralDeclarativeI65I74SurfaceS3SeedInput578

/-! Connect the physical readback to the original authored *frame*.
This is a pending child location, not an elected result or an old
PrecheckedHead. Written position determines the only used capture. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Frame580
open Complete580 RawHandoff578
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open SourceSupport502 (OriginalRequest502)
open InputCoordinates475 (rawAt)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeEmissionForest322 (Placement)

def exactClause (x : Receipt) : GeneralDeclarations.Clause :=
  ⟨x.parent.clauseSpan.startByte,key x.parent.childRoleSource,[.var x.parent.binderKey],[]⟩

/-- The clause uses the same declaration, real pattern binder, child
role source and original byte position as the returned receipt. -/
theorem exact_registry_shape_of_receipt {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} {x : Receipt} (sc : SyntaxScope f)
    (es : ExactStage f q c p s) (orig : Original f q c x) :
    ∃ r, s.registry[x.parent.registryOrdinal]? = some r ∧ r.source = x.parent.source ∧
      r.declaration.role = x.parentRole ∧
      r.declaration.head = [.app listKey [.var x.parent.binderKey]] ∧
      r.declaration.requirements = [exactClause x] ∧
      r.declaration.outputBinders = [] := by
  obtain ⟨d,cl,loc,literal,span,child,hl,hb⟩ := orig.1
  obtain ⟨e,j,jloc,jrole,_,jkey⟩ := orig.2.1
  have de := (Prod.mk.inj (Option.some.inj (loc.symm.trans jloc))).1
  subst e
  obtain ⟨r,atR,source,registry,_,_⟩ := Boundary577.original_ordinal_is_covered es loc
  obtain ⟨role,seen,roleKey⟩ := registry.2.1
  have sameRole := Shell578.original_role_owner_unique sc ⟨d.method,seen⟩ ⟨c.method,jrole⟩
  obtain ⟨pat,original,head⟩ := registry.2.2.1
  rw [hl] at original
  change pat = .app listKey [.var (key x.parent.source)] at original
  have req := registry.2.2.2.1
  unfold RequirementsOf at req
  rw [literal] at req
  obtain ⟨childIdx,childAt,reqEq⟩ := req
  have sameChild := Shell578.original_role_owner_unique sc childAt child
  refine ⟨r,atR,source,roleKey.trans ((congrArg key sameRole).trans jkey.symm),?_,?_,registry.2.2.2.2.2⟩
  · rw [head,original,hb]
  · rw [reqEq,sameChild,exactClause,span,hb]

def pointCapture (n : Nat) : Capture := ⟨n,n,n⟩

/-- All other places are unused: the source has no compound arguments,
associated outputs, output binders or target slots. -/
def shapePlacement : Placement := ⟨fun _ _ => pointCapture 0,fun _ _ => 0⟩

def shapeInput (x : Receipt) (b : Nat) : Capture :=
  if b = x.parent.binderKey then pointCapture x.pointSlot else pointCapture 0

theorem exactly_one_provisional_child_of_frame {q : GeneralDeclarativeI65.Request}
    {core : GeneralDeclarativeI65.State} (x : Receipt)
    (f : AuthoredBodyFrame393 core q)
    (clause : f.decl.requirements = [exactClause x])
    (noOutput : f.decl.outputBinders = [])
    (incoming : f.input = shapeInput x)
    (path : x.childPath = q.occurrence ++ [0]) :
    frameWhereKids400 f = [provisionalChildRequest x] := by
  have lookup : f.names.input x.parent.binderKey = pointCapture x.pointSlot := by
    simp [AuthoredBodyFrame393.names,GeneralDeclarativeFrameReadback325.sourceNames,
      GeneralDeclarativeProducedNames325.table,GeneralDeclarations.Declaration.outputNames,
      noOutput,incoming,shapeInput]
  unfold frameWhereKids400
  rw [AuthoredBodyFrame393.clauses,clause]
  simp only [List.map_cons,List.map_nil,AuthoredBodyFrame393.whereFor,
    GeneralDeclarativeI65.children,List.zipIdx_cons,List.zipIdx_nil,Nat.zero_add]
  rw [provisionalChildRequest,path]
  simp only [GeneralDeclarativeSourceEmission322.demand,exactClause,
    GeneralDeclarativeSourceEmission322.inputs,GeneralDeclarativeSourceEmission322.useArg,
    GeneralDeclarationPatterns.normalize,List.map_nil,lookup,pointCapture]

/-- No selected dictionary or solver model is used. Uniqueness of the
written root is only required to enter the existing old FullProblem. -/
theorem original_receipt_has_an_actual_frame {f : File} {q : Nat} {c : Call}
    {t : Tape} {p : TypedPrefix} {s : Stage} {x : Receipt} {i : Nat} {n : String}
    (sc : SyntaxScope f) (ep : ExactPrefix f q c t p) (es : ExactStage f q c p s)
    (root : RootRole f c i n) (orig : Original f q c x) :
    let problem := atWrittenRoot p s i
    ∃ (f0 : AuthoredBodyFrame393 problem.old.state.core problem.old.root),
      f0.ordinal = x.parent.registryOrdinal ∧
      f0.decl.id = key x.parent.source ∧
      f0.decl.head = [.app listKey [.var x.parent.binderKey]] ∧
      f0.decl.requirements = [exactClause x] ∧
      f0.input x.parent.binderKey = pointCapture x.pointSlot ∧
      frameWhereKids400 f0 = [provisionalChildRequest x] ∧
      OriginalRequest502 problem.old.state problem.old.root (provisionalChildRequest x) := by
  have ⟨r,loc,rsource,parentRole,hd,req,outs⟩ := exact_registry_shape_of_receipt sc es orig
  obtain ⟨_,_,registry,_,_⟩ := es.exactRegistry x.parent.registryOrdinal r loc
  have declID : r.declaration.id = key x.parent.source := registry.1.trans (congrArg key rsource)
  obtain ⟨d,j,_,isRole,_,writtenKey⟩ := orig.2.1
  have mem := written_method_role_exact.mpr isRole
  have same : j = i := by
    rw [root] at mem
    exact congrArg Prod.fst (List.mem_singleton.mp mem)
  let problem := atWrittenRoot p s i
  have atRegistry : (authoredRegistry problem.old.state.core.current).declarations[x.parent.registryOrdinal]? =
      some r.declaration := by
    change s.bundle.declarations[x.parent.registryOrdinal]? = some r.declaration
    simp [es.bundleDeclarations,List.getElem?_map,loc]
  have vis : r.declaration ∈ GeneralDeclarativeI65.visible problem.old.state.core problem.old.root := by
    refine List.mem_filter.mpr ⟨List.mem_of_getElem? atRegistry,?_⟩
    change (r.declaration.role == key i) = true
    simp [parentRole,writtenKey,same]
  let f0 : AuthoredBodyFrame393 problem.old.state.core problem.old.root :=
    ⟨x.parent.registryOrdinal,r.declaration,atRegistry,vis,shapePlacement,shapeInput x⟩
  have child : frameWhereKids400 f0 = [provisionalChildRequest x] := by
    apply exactly_one_provisional_child_of_frame x f0 req outs rfl
    change x.childPath = [p.call.owner] ++ [0]
    rw [ep.exactOccurrence.owner]
    exact orig.2.2.2.2.2.2.2
  refine ⟨f0,rfl,declID,hd,req,by simp [f0,shapeInput],child,?_⟩
  exact .whereChild .root f0 (by rw [child]; exact List.mem_cons_self)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Frame580
