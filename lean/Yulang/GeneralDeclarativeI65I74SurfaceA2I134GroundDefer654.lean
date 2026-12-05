import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalValue654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

private theorem prelude_index_exists {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {i : Nat} {d : Decl629} (atRow : p.source.decls[i]? = some d) :
    ∃ kept, p.lexical[i]? = some kept := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := pre
  rw [src,List.getElem?_map] at atRow
  cases loc : p.lexical[i]? with
  | none => simp [loc] at atRow
  | some kept => exact ⟨kept,rfl⟩

def ClosedWhereWritten (files : List OriginalFile) (p : PreludePacket) (w : WhereAt)
    (req : GroundWhereRequest) (leaf : I123.LeafOrigin) : Prop :=
  WindowInOriginal files w.clause.emit.toUTF8 w.span ∧
  GroundWhereRequestWritten w req ∧
  (∃ tag row, EnumWritten p.source req.seed tag row) ∧
  LeafWritten p.source req.seed (groundWhereScope w req.seed req.slot req.expect) leaf

/-- Ground where input has been linked to original source, a uniquely
written unary leaf, and its enum. Only the post-election named-output
comparison now distinguishes ready materialization from non-readiness.
This is not a rejection theorem for arbitrary where clauses. -/
theorem closed_where_materializes_iff_name {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {w : WhereAt} {req : GroundWhereRequest} {leaf : I123.LeafOrigin}
    (closed : ClosedWhereWritten files p w req leaf) :
    (∃ result, readGroundWhereLeaf files p w = some result) ↔ leaf.ty.nominal = req.expect := by
  obtain ⟨bytes,request,⟨tag,row,enum⟩,auth⟩ := closed
  obtain ⟨b,read,exactChild⟩ := authored_child_replays auth
  have seed := (enum_lookup_iff _ _ _ _).mpr enum
  have rr := (ground_where_request_exact _ _).mpr request
  have rwc := (certify_original_exact _ _ _ _).mpr ⟨rfl,bytes⟩
  have left := exactChild.1
  have right := exactChild.2.1
  have ty := exactChild.2.2.2.2.1
  constructor
  · rintro ⟨result,parsed⟩
    have mismatch : b.ty.nominal = req.expect := by
      by_cases ne : b.ty.nominal = req.expect
      · exact ne
      · simp [readGroundWhereLeaf,rwc,rr,seed,read,ne] at parsed
    simpa only [ty] using mismatch
  · intro name
    obtain ⟨impl,hi⟩ := prelude_index_exists pre auth.2.2.1
    obtain ⟨role,hr⟩ := prelude_index_exists pre auth.2.2.2.1.1
    have hi' : p.lexical[b.seat]? = some impl := left.symm ▸ hi
    have hr' : p.lexical[b.holder]? = some role := right.symm ▸ hr
    obtain ⟨sites,ht,hb⟩ := retained_child_tokens_total pre auth exactChild
    have openedT := (relocate_prelude_token_exact _ _ _ _ _).mpr ht
    have openedB := (relocate_prelude_token_exact _ _ _ _ _).mpr hb
    have eq : b.ty.nominal = req.expect := by simpa only [ty] using name
    rw [eq] at openedT
    refine ⟨⟨req,b,impl.original,role.original,sites.typeAt,sites.bodyAt⟩,?_⟩
    simp [readGroundWhereLeaf,rwc,rr,seed,read,eq,hi',hr',openedT,openedB]

theorem closed_where_exact_false_name {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {w : WhereAt} {req : GroundWhereRequest} {leaf : I123.LeafOrigin}
    (closed : ClosedWhereWritten files p w req leaf) :
    readGroundWhereLeaf files p w = none ↔ leaf.ty.nominal ≠ req.expect := by
  constructor
  · intro empty name
    obtain ⟨result,rd⟩ := (closed_where_materializes_iff_name pre closed).mpr name
    rw [empty] at rd
    contradiction
  · intro diff
    cases rd : readGroundWhereLeaf files p w with
    | none => rfl
    | some x => exact False.elim (diff ((closed_where_materializes_iff_name pre closed).mp ⟨x,rd⟩))

structure ClosedInspection654 where
  request : GroundWhereRequest
  child : GroundChild
  tokens : ChildTokens654
  deriving DecidableEq, Repr

/-- Read a bounded child that has a fully authored ground target, without
making any named-output test. This is a read-only witness, not election
and not a diagnosis for the language. -/
def inspectClosedWhere (files : List OriginalFile) (p : PreludePacket) (w : WhereAt) :
    Option ClosedInspection654 := do
  let _ ← certifySlice files w.span w.clause.emit
  let req ← readGroundWhereRequest w
  let _ ← getEnum p.source req.seed
  let child ← groundChild p.source req.seed (groundWhereScope w req.seed req.slot req.expect)
  let tokens ← readChildTokens files p child
  return ⟨req,child,tokens⟩

def ClosedInspectionWritten (files : List OriginalFile) (p : PreludePacket) (w : WhereAt)
    (out : ClosedInspection654) : Prop :=
  ∃ leaf, ClosedWhereWritten files p w out.request leaf ∧
    ExactChild p.source out.request.seed
      (groundWhereScope w out.request.seed out.request.slot out.request.expect) leaf out.child ∧
    ChildTokensWritten files p out.child out.tokens

theorem closed_where_inspection_exact (files : List OriginalFile) (p : PreludePacket) (w : WhereAt)
    (out : ClosedInspection654) :
    inspectClosedWhere files p w = some out ↔ ClosedInspectionWritten files p w out := by
  constructor
  · intro rd
    simp only [inspectClosedWhere,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨s,written,r,rr,⟨enumRow,enumTag⟩,enum,b,rd,tokens,rt,e⟩ := rd
    cases Option.some.inj e
    obtain ⟨srcWindow,tokenBytes⟩ := (certify_original_exact _ _ _ _).mp written
    obtain ⟨leaf,auth,child⟩ := actual_child_has_authored_origin rd
    exact ⟨leaf,⟨srcWindow ▸ tokenBytes,(ground_where_request_exact _ _).mp rr,
      ⟨enumTag,enumRow,(enum_lookup_iff _ _ _ _).mp enum⟩,auth⟩,
      child,(read_child_tokens_exact _ _ _ _).mp rt⟩
  · rintro ⟨leaf,⟨bytes,request,⟨tag,row,enum⟩,auth⟩,exactChild,tokens⟩
    have cert := (certify_original_exact _ _ _ _).mpr ⟨rfl,bytes⟩
    have req := (ground_where_request_exact _ _).mpr request
    have en := (enum_lookup_iff _ _ _ _).mpr enum
    obtain ⟨b,release,ex⟩ := authored_child_replays auth
    have same := original_child_unique _ _ _ _ _ _ ex exactChild
    have child := same ▸ release
    have tok := (read_child_tokens_exact _ _ _ _).mpr tokens
    cases out
    simp [inspectClosedWhere,cert,req,en,child,tok]

theorem independent_closed_inspection_total {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {w : WhereAt} {req : GroundWhereRequest} {leaf : I123.LeafOrigin}
    (closed : ClosedWhereWritten files p w req leaf) :
    ∃ out, inspectClosedWhere files p w = some out ∧ out.request = req ∧
      ExactChild p.source req.seed (groundWhereScope w req.seed req.slot req.expect) leaf out.child := by
  obtain ⟨b,_,exactChild⟩ := authored_child_replays closed.2.2.2
  obtain ⟨tokens,tok⟩ := retained_child_tokens_total pre closed.2.2.2 exactChild
  refine ⟨⟨req,b,tokens⟩,(closed_where_inspection_exact _ _ _ _).mpr ?_,rfl,exactChild⟩
  exact ⟨leaf,closed,exactChild,tok⟩

theorem closed_where_inspection_name_controls_readiness {files : List OriginalFile}
    {q : OriginalOccurrence} {p : PreludePacket} (pre : PreludeOriginWritten files q p)
    {w : WhereAt} {out : ClosedInspection654} (read : inspectClosedWhere files p w = some out) :
    readGroundWhereLeaf files p w = none ↔ out.child.ty.nominal ≠ out.request.expect := by
  obtain ⟨leaf,closed,exactChild,_⟩ := (closed_where_inspection_exact _ _ _ _).mp read
  rw [exactChild.2.2.2.2.1]
  exact closed_where_exact_false_name pre closed

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
