import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LeafWrite607

/-! Inspect the readback of the already-appended child row. An open
binder only receives pending evidence, never a settlement or grant. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key)
open CommonNominalFullCarrier (nominal)

inductive OutputReadback where
  | closed (written expected : Nat) (agrees : Bool)
  | pendingCapture (binder written : Nat)
  deriving DecidableEq, Repr

def comparePosted (x : PostedLiteral) : Option OutputReadback :=
  match x.input.expected.rhs with
  | .app expected [] => some (.closed x.postCtor expected (x.postCtor == expected))
  | .var binder => some (.pendingCapture binder x.postCtor)
  | _ => none

def readAfterWrite (b : ByteArray) (q : Nat) : Option (PostedLiteral × OutputReadback) := do
  let posted ← writeAndRead b q
  let result ← comparePosted posted
  return (posted,result)

def ExactOutputReadback (_f : File) (p : Prepared) (x : PostedLiteral) : OutputReadback → Prop
  | .closed written expected test =>
    written = x.postCtor ∧ x.input.expected.rhs = .app expected [] ∧
    (test = true ↔
      (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 = nominal expected [])
  | .pendingCapture bind written =>
    written = x.postCtor ∧ bind = key x.input.child.demand.parent.implOwner + 1 ∧
    x.input.expected.rhs = .var bind

private theorem nominals_at_no_arguments_have_distinct_constructor_ids (u v : Nat) :
    nominal u [] = nominal v [] ↔ u = v := by
  constructor
  · intro e
    change (.nominal u [] : CommonNominalFullCarrier.Ty) = .nominal v [] at e
    injection e
  · intro e
    rw [e]

theorem the_original_post_write_readback_is_exact
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {x : PostedLiteral}
    (written : ExactPostedLiteral b f q c p x) :
    ∃ result, comparePosted x = some result ∧ ExactOutputReadback f p x result := by
  obtain ⟨w,_,_,_,_,_,_,piece⟩ := written.source.clause
  cases h : w.expected with
  | named n =>
    rw [h] at piece
    obtain ⟨origin,_,tag⟩ := piece
    refine ⟨.closed x.postCtor (key origin) (x.postCtor == key origin),?_,rfl,tag,?_⟩
    · simp [comparePosted,tag]
    · have active : (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
          nominal x.postCtor [] := by simp [overwriteLiteral,written.literal] <;> rfl
      rw [active]
      change (x.postCtor == key origin) = true ↔
        (nominal x.postCtor [] : CommonNominalFullCarrier.Ty) = nominal (key origin) []
      exact beq_iff_eq.trans (nominals_at_no_arguments_have_distinct_constructor_ids _ _).symm
  | outVar name =>
    rw [h] at piece
    let bind := key x.input.child.demand.parent.implOwner + 1
    have eq : x.input.expected.rhs = .var bind := piece
    exact ⟨.pendingCapture bind x.postCtor,by simp [comparePosted,eq],rfl,rfl,eq⟩

theorem original_call_compares_only_its_actual_post_write_value
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {child : PreHead.Ground.ChildReceipt}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (sourceChild : PreHead.Ground.readSoleOrdinaryChild b q = some child) :
    ∃ p ss posted result, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readAfterWrite b q = some (posted,result) ∧ posted.input.child = child ∧
      ExactPostedLiteral b f q c p posted ∧ ExactOutputReadback f p posted result := by
  obtain ⟨p,ss,posted,roster,exactRoster,ran,childIs,written⟩ :=
    unchanged_scoped_original_posted_literal_holds b f q c child auth call sourceChild
  obtain ⟨result,compare,exact⟩ := the_original_post_write_readback_is_exact written
  exact ⟨p,ss,posted,result,roster,exactRoster,by simp [readAfterWrite,ran,compare],
    childIs,written,exact⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
