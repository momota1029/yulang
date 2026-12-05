import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Prelude653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

theorem retained_prelude_block {a bs ks} (read : PreludeWritten a bs ks) (k : KeptDecl)
    (m : k ∈ ks) :
    k.original ∈ bs ∧ parseDecl629 k.original.text = some k.decl ∧ k.decl.emit = k.original.text := by
  induction read with
  | nil => simp at m
  | skip _ _ ih =>
    obtain ⟨block,decl,spelling⟩ := ih m
    exact ⟨List.mem_cons_of_mem _ block,decl,spelling⟩
  | keep _ rd spelling _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨List.mem_cons_self,rd,spelling⟩
    · obtain ⟨block,decl,emit⟩ := ih m
      exact ⟨List.mem_cons_of_mem _ block,decl,emit⟩

theorem actual_prelude_decl_original (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PreludePacket) (known : PreludeOriginWritten files q p) (i : Nat) (k : KeptDecl)
    (loc : p.lexical[i]? = some k) : ∃ f,
    files.filter (fun fp => fp.path == q.path) = [f] ∧
    IsOriginalBlock f k.original ∧
    f.bytes.extract k.original.origin.lo k.original.origin.hi = k.decl.emit.toUTF8 ∧
    p.source.decls[i]? = some k.decl := by
  obtain ⟨r,_,_,_,_,entry,_,_,_,inventory,sourceEq,_⟩ := known
  have seen : k ∈ p.lexical := by
    obtain ⟨idx,h⟩ := List.getElem?_eq_some_iff.mp loc
    exact h ▸ List.getElem_mem idx
  obtain ⟨inPrefix,_,emit⟩ := retained_prelude_block inventory k seen
  have inCore : k.original ∈ r.core := by
    unfold prefixBeforeRelease at inPrefix
    exact (List.dropLast_sublist r.core).subset ((List.dropLast_sublist r.core.dropLast).subset inPrefix)
  obtain ⟨_,funiq,⟨bs,blocks,_,core⟩,_,_,_⟩ := entry
  have raw : k.original ∈ bs := List.mem_of_mem_drop (core ▸ inCore)
  obtain ⟨_,_,_,_,_,_,_,_,windows⟩ := blocks
  have window := windows _ raw
  refine ⟨r.file,funiq,window,window.2.2.2.trans (congrArg String.toUTF8 emit.symm),?_⟩
  rw [sourceEq]
  simp [loc]

def renumberReceiver (n : Nat) : Shape → Shape
  | .nominal k => .nominal k
  | .list a => .list (renumberReceiver n a)
  | .record l a => .record l (renumberReceiver n a)
  | .cycle _ => .cycle n

def shapeAtRead (g : I121.FreshGraph) : WrittenArg → Shape
  | .atom n _ => .nominal n
  | .direct .. => .cycle g.actualItem
  | .listed .. => .list (.cycle g.actualItem)
  | .record l .. => .record l (.cycle g.actualItem)

def PreludeAgrees (p : PreludePacket) (d : DirectRead) : Prop :=
  p.source.consumer.binding = d.scope.input.argument.call.binding ∧
  p.source.consumer.method = d.scope.input.argument.call.method ∧
  readRecNames d.scope.input.argument.call.receiver =
    some (p.source.consumer.callee,p.source.consumer.argument) ∧
  renumberReceiver p.graph.actualItem d.scope.receiver =
    shapeAtRead p.graph d.scope.input.argument.call.receiver

instance (p : PreludePacket) (d : DirectRead) : Decidable (PreludeAgrees p d) := by
  unfold PreludeAgrees; infer_instance

structure TypedPlainPacket where
  original : DirectRead
  prelude : PreludePacket
  producerRoot : KeptDecl
  leftImpl : KeptDecl
  rightImpl : KeptDecl
  leftHolder : KeptDecl
  rightHolder : KeptDecl
  deriving DecidableEq, Repr

def runTypedPlain (files : List OriginalFile) (q : OriginalOccurrence) :
    Option TypedPlainPacket := do
  let orig ← runDirect files q
  let p ← runPrelude files q
  if PreludeAgrees p orig then
    let parent ← p.lexical[p.release.base.root]?
    let left ← p.lexical[p.release.left.seat]?
    let right ← p.lexical[p.release.right.seat]?
    let lHold ← p.lexical[p.release.left.holder]?
    let rHold ← p.lexical[p.release.right.holder]?
    return ⟨orig,p,parent,left,right,lHold,rHold⟩
  else none

def TypedPlainWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) : Prop :=
  DirectResultWritten files q p.original ∧ PreludeOriginWritten files q p.prelude ∧
  PreludeAgrees p.prelude p.original ∧
  p.prelude.lexical[p.prelude.release.base.root]? = some p.producerRoot ∧
  p.prelude.lexical[p.prelude.release.left.seat]? = some p.leftImpl ∧
  p.prelude.lexical[p.prelude.release.right.seat]? = some p.rightImpl ∧
  p.prelude.lexical[p.prelude.release.left.holder]? = some p.leftHolder ∧
  p.prelude.lexical[p.prelude.release.right.holder]? = some p.rightHolder

theorem typed_plain_source (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) (run : runTypedPlain files q = some p) :
    TypedPlainWritten files q p := by
  unfold runTypedPlain at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨d,dr,p,pr,rest⟩ := run
  split at rest
  · rename_i agree
    obtain ⟨par,parAt,l,lAt,r,rAt,lh,lhAt,rh,rhAt,same⟩ := by
      simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using rest
    cases Option.some.inj same
    exact ⟨(direct_result_exact _ _ _).mp dr,original_prelude_sound _ _ _ pr,
      agree,parAt,lAt,rAt,lhAt,rhAt⟩
  · contradiction

theorem typed_plain_all_producer_origins (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) (run : runTypedPlain files q = some p) :
    ∀ k ∈ [p.producerRoot,p.leftImpl,p.rightImpl,p.leftHolder,p.rightHolder],
      ∃ f, files.filter (fun fp => fp.path == q.path) = [f] ∧
        IsOriginalBlock f k.original ∧
        f.bytes.extract k.original.origin.lo k.original.origin.hi = k.decl.emit.toUTF8 := by
  obtain ⟨_,pre,_,root,left,right,lh,rh⟩ := typed_plain_source _ _ _ run
  have one (i : Nat) (k : KeptDecl) (seen : p.prelude.lexical[i]? = some k) :
      ∃ f, files.filter (fun fp => fp.path == q.path) = [f] ∧
        IsOriginalBlock f k.original ∧
        f.bytes.extract k.original.origin.lo k.original.origin.hi = k.decl.emit.toUTF8 := by
    obtain ⟨f,loaded,original,bytes,_⟩ := actual_prelude_decl_original _ _ _ pre _ _ seen
    exact ⟨f,loaded,original,bytes⟩
  intro k m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact one _ _ root
  · exact one _ _ left
  · exact one _ _ right
  · exact one _ _ lh
  · exact one _ _ rh

def renumberInspection (node : Nat) : Test → Test
  | .miss => .miss
  | .captureOrMatch => .captureOrMatch
  | .reaches path _ => .reaches path node

theorem visit_renumbered (p : Pat) (v : Shape) (n : Nat) :
    visit p (renumberReceiver n v) = renumberInspection n (visit p v) := by
  have under (t : Test) : (renumberInspection n t).under = renumberInspection n t.under := by
    cases t <;> rfl
  induction p generalizing v with
  | var => rfl
  | nominal =>
    cases v <;> simp [visit,renumberReceiver,renumberInspection]
    split <;> rfl
  | list p ih =>
    cases v <;> simp only [visit,renumberReceiver,ih,under] <;> rfl
  | record l p ih =>
    cases v <;> simp only [visit,renumberReceiver,ih,under] <;> try rfl
    split <;> rfl

/-- Recursion identifiers are evidence labels, not criterion for choice.
Replacing the written original deterministic recursion ordinal by the
recovered typed graph node preserves every outcome of the plain scanner,
even the exact selected authored head when there is one. -/
theorem plain_election_renumbered (v : Shape) (n : Nat) (heads : List HeadRead) :
    plainElection (renumberReceiver n v) heads = plainElection v heads := by
  have roots : rootInspection (renumberReceiver n v) = rootInspection v := by cases v <;> rfl
  have fit : firstMatch (renumberReceiver n v) = firstMatch v := by
    funext h
    unfold firstMatch
    rw [visit_renumbered]
    cases visit h.head.first v <;> rfl
  have strict : firstStrict (renumberReceiver n v) = firstStrict v := by
    funext h
    unfold firstStrict
    rw [visit_renumbered]
    cases visit h.head.first v <;> rfl
  simp [plainElection,roots,fit,strict]

theorem typed_plain_election_at_recovered_graph (files : List OriginalFile)
    (q : OriginalOccurrence) (p : TypedPlainPacket) (run : runTypedPlain files q = some p) :
    plainElection
      (shapeAtRead p.prelude.graph p.original.scope.input.argument.call.receiver)
      p.original.scope.input.visible = p.original.scope.election := by
  obtain ⟨⟨_,_,_,_,_,written⟩,_,agree,_⟩ := (show OriginalPlainElectionWritten files q p.original.scope ∧
      PreludeOriginWritten files q p.prelude ∧ PreludeAgrees p.prelude p.original ∧ True from
    let claim := typed_plain_source _ _ _ run
    ⟨claim.1.1,claim.2.1,claim.2.2.1,trivial⟩)
  rw [← agree.2.2.2,plain_election_renumbered]
  exact (plain_election_exact _ _ _).mpr written

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
