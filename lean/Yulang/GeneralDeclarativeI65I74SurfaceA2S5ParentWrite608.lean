import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ParentRhs608
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5BothWriteModel608

/-! Read child and parent from the one canonical assignment after
the two actual writes. This stage does not grant release. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5

structure PostedParent where
  plan : ParentRhs
  parentAddress : Nat
  parentSlot : Nat
  childAfter : Nat
  parentAfter : Nat
  deriving DecidableEq, Repr

def readParentAfterWrite (b : ByteArray) (q : Nat) : Option PostedParent := do
  let plan ← readParentRhs b q
  let (p,_) ← rosterOriginal b q
  let old := plan.child
  let after := appendParentLiteral p.scheme old.outputSlot old.input.ctor plan.source.id plan.ctor
  let addr := old.rawAddress + 1
  let childEq ← after.equations[old.rawAddress]?
  let parentEq ← after.equations[addr]?
  let m := postBoth p.leastModel childEq.left old.input.ctor parentEq.left plan.ctor
  let child ← readNullary (m childEq.left).1
  let parent ← readNullary (m parentEq.left).1
  return ⟨plan,addr,parentEq.left,child,parent⟩

structure ExactParentPost (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (out : PostedParent) : Prop where
  original : ExactParentRhs b f q c p out.plan
  rawAddress : out.parentAddress = out.plan.child.rawAddress+1
  physicalSlot : out.parentSlot = out.plan.source.id
  previousRow : (appendParentLiteral p.scheme out.plan.child.outputSlot out.plan.child.input.ctor
    out.parentSlot out.plan.ctor).equations[out.plan.child.rawAddress]? =
      some (literalRow out.plan.child.outputSlot out.plan.child.input.ctor)
  laterRow : (appendParentLiteral p.scheme out.plan.child.outputSlot out.plan.child.input.ctor
    out.parentSlot out.plan.ctor).equations[out.parentAddress]? =
      some (literalRow out.parentSlot out.plan.ctor)
  fit : GeneralDeclarativeHead320.Models
    (appendParentLiteral p.scheme out.plan.child.outputSlot out.plan.child.input.ctor out.parentSlot out.plan.ctor)
    (postBoth p.leastModel out.plan.child.outputSlot out.plan.child.input.ctor out.parentSlot out.plan.ctor)
  sameChild : out.childAfter = out.plan.child.postCtor
  actualParent : out.parentAfter = out.plan.ctor

/-- Given the actual settled parent RHS, the later real row preserves
the earlier child write and reads out both values from the same model. -/
theorem actual_original_parent_write_has_a_fitted_two_row_readback
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat} {plan : ParentRhs}
    (roster : rosterOriginal b q = some (p,ss)) (state : ExactOriginalRoster b f q c p ss)
    (run : readParentRhs b q = some plan) (source : ExactParentRhs b f q c p plan) :
    ∃ out, readParentAfterWrite b q = some out ∧ out.plan = plan ∧ ExactParentPost b f q c p out := by
  have orig := source.settled.written
  have addr := orig.freshAddress
  have ⟨oldAt,newAt⟩ := two_real_literals_are_read_at_their_consecutive_original_addresses
    p.scheme plan.child.outputSlot plan.child.input.ctor plan.source.id plan.ctor
  rw [←addr] at oldAt newAt
  have ⟨oldValue,newValue⟩ := the_second_literal_read_is_from_the_same_model_as_the_first
    p.leastModel (result := plan.child.input.ctor) (value := plan.ctor) source.notChild
  have fit := the_second_fresh_literal_preserves_the_first_and_fits_the_complete_graph
    state.prepared.scheme.prefixExact orig.model source.fresh source.notChild (value := plan.ctor)
  let result : PostedParent := ⟨plan,plan.child.rawAddress+1,plan.source.id,plan.child.input.ctor,plan.ctor⟩
  refine ⟨result,?_,rfl,⟨source,rfl,rfl,oldAt,newAt,fit,orig.literal.symm,rfl⟩⟩
  simp [readParentAfterWrite,run,roster,oldAt,newAt,literalRow,oldValue,newValue,result]

theorem the_actual_closed_mismatch_can_never_write_a_parent_output
    {b : ByteArray} {q : Nat} {x : PostedLiteral} {a e : Nat}
    (late : readAfterWrite b q = some (x,.closed a e false)) :
    readParentAfterWrite b q = none := by
  simp [readParentAfterWrite,readParentRhs,readSettlement,late,settleReadback]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
