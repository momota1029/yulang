import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputRecover607

/-! Append the actual child literal row at its reserved output slot,
then read the canonical assignment updated by that write. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (receiverType itemType rhsType returned RootRow RecRhsRow NamedItemRow key listKey labelKey)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Ty Subtype Equivalent nominal)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def overwriteLiteral (m : Assignment) (slot ctor : Nat) : Assignment :=
  fun n => (if n = slot then nominal ctor [] else (m n).1,(m n).2)

def literalRow (slot ctor : Nat) : GeneralDeclarativeHead320.Equation :=
  ⟨slot,.nominal ctor []⟩

def appendLiteral (s : Scheme) (slot ctor : Nat) : GeneralDeclarativeHead320.State :=
  {raw s with equations := (raw s).equations ++ [literalRow slot ctor]}

def readNullary : Ty → Option Nat
  | .nominal ctor [] => some ctor
  | _ => none

structure PostedLiteral where
  input : LiteralInputs
  callOwner : Nat
  writerOwner : Nat
  writerOrdinal : Nat
  tokenStart : Nat
  rawAddress : Nat
  outputSlot : Nat
  postCtor : Nat
  deriving DecidableEq, Repr

def writeAndRead (b : ByteArray) (q : Nat) : Option PostedLiteral := do
  let x ← readInputs b q
  let (p,_) ← rosterOriginal b q
  let address := (raw p.scheme).equations.length
  let graph := appendLiteral p.scheme x.writer.id x.ctor
  let eqn ← graph.equations[address]?
  let post := overwriteLiteral p.leastModel eqn.left x.ctor
  let observed ← readNullary (post eqn.left).1
  return ⟨x,q,x.writer.source,x.writer.implOrdinal,x.writer.mark.span.startByte,address,eqn.left,observed⟩

theorem literal_overwrite_keeps_every_other_input_and_all_rows
    (m : Assignment) (slot ctor n : Nat) (old : n ≠ slot) :
    overwriteLiteral m slot ctor n = m n ∧
    (overwriteLiteral m slot ctor slot).1 = nominal ctor [] := by
  simp [overwriteLiteral,old] <;> rfl

theorem literal_overwrite_models_the_actual_appended_graph
    {f : File} {q : Nat} {c : Call} {s : Scheme} {m : Assignment} {slot ctor : Nat}
    (ex : S2.ExactPrefix f q c s.originalPrefix)
    (fit : GeneralDeclarativeHead320.Models (raw s) m)
    (fresh : notOldInputSlot f q slot) :
    GeneralDeclarativeHead320.Models (appendLiteral s slot ctor) (overwriteLiteral m slot ctor) := by
  let post := overwriteLiteral m slot ctor
  have keep (n : Nat) (different : slot ≠ n) : (post n).1 = (m n).1 := by
    simp [post,overwriteLiteral,different.symm]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a atA
    exact False.elim (List.not_mem_nil atA)
  · intro e mem
    change e ∈ s.originalPrefix.edges at mem
    have exactEdge := (ex.2.2.2.2.1 e).mp mem
    have original := fit.1.2 e mem
    rcases exactEdge with ⟨i,r,written,rfl⟩ | ⟨i,r,_,_,_,written,_,_,path⟩
    · change Subtype (post (rhsType i)).1 (post (returned i)).1
      rw [keep _ (fresh.2.2 i r written).2,keep _ (fresh.2.2 i r written).1]
      exact original
    · rcases path with rfl | rfl
      · change Subtype (post (returned i)).1 (post (itemType q)).1
        rw [keep _ (fresh.2.2 i r written).1,keep _ fresh.2.1]
        exact original
      · change Subtype (post (itemType q)).1 (post (returned i)).1
        rw [keep _ fresh.2.1,keep _ (fresh.2.2 i r written).1]
        exact original
  · intro eqn mem
    change eqn ∈ (raw s).equations ++ [literalRow slot ctor] at mem
    rcases List.mem_append.mp mem with old | added
    · have original := fit.2 eqn old
      rcases (actual_prefix_equation_iff ex).mp old with
        rfl | ⟨_,_,i,_,_,rfl⟩ | ⟨i,r,written,rfl⟩
      · change Equivalent (post (receiverType q)).1 (nominal listKey [.inl (post (itemType q)).1])
        rw [keep _ fresh.1,keep _ fresh.2.1]
        exact original
      · change Equivalent (post (itemType q)).1 (nominal (key i) [])
        rw [keep _ fresh.2.1]
        exact original
      · change Equivalent (post (rhsType i)).1
          (CommonNominalFullCarrier.record (labelKey r.field) (post (returned i)).1 .emptyRecord)
        rw [keep _ (fresh.2.2 i r written).2,keep _ (fresh.2.2 i r written).1]
        exact original
    · have same := List.mem_singleton.mp added
      subst eqn
      change Equivalent (post slot).1 (nominal ctor [])
      have setValue : (post slot).1 = nominal ctor [] := by simp [post,overwriteLiteral] <;> rfl
      rw [setValue]
      exact eqv_refl _

theorem appended_literal_is_read_at_the_actual_last_raw_address (s : Scheme) (slot ctor : Nat) :
    (appendLiteral s slot ctor).equations[(raw s).equations.length]? =
      some (literalRow slot ctor) := by
  change ((raw s).equations ++ [literalRow slot ctor])[(raw s).equations.length]? = _
  rw [List.getElem?_append_right (by omega)]
  simp

structure ExactPostedLiteral (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (x : PostedLiteral) : Prop where
  source : ExactLiteralInputs b f q c p x.input
  sameCall : x.callOwner = q
  sameWriter : x.writerOwner = x.input.writer.source ∧ x.writerOrdinal = x.input.writer.implOrdinal
  sameToken : x.tokenStart = x.input.produced.id
  freshAddress : x.rawAddress = (raw p.scheme).equations.length
  reserved : x.outputSlot = x.input.writer.id
  written : (appendLiteral p.scheme x.outputSlot x.input.ctor).equations[x.rawAddress]? =
    some (literalRow x.outputSlot x.input.ctor)
  model : GeneralDeclarativeHead320.Models (appendLiteral p.scheme x.outputSlot x.input.ctor)
    (overwriteLiteral p.leastModel x.outputSlot x.input.ctor)
  readAfter : readNullary (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
    some x.postCtor
  literal : x.postCtor = x.input.ctor

def ScopedOriginalPostedLiteral607 : Prop :=
  ∀ b f q c child, AuthoredFile b f → CallAt f q c → PreHead.Ground.readSoleOrdinaryChild b q = some child →
    ∃ p ss posted, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      writeAndRead b q = some posted ∧ posted.input.child = child ∧ ExactPostedLiteral b f q c p posted

theorem unchanged_scoped_original_posted_literal_holds : ScopedOriginalPostedLiteral607 := by
  intro b f q c child auth call ran
  obtain ⟨p,ss,x,roster,exactRoster,inputs,sameChild,source⟩ :=
    unchanged_scoped_original_literal_inputs_hold b f q c child auth call ran
  have writeAddr := appended_literal_is_read_at_the_actual_last_raw_address p.scheme x.writer.id x.ctor
  have fits := literal_overwrite_models_the_actual_appended_graph exactRoster.prepared.scheme.prefixExact
    exactRoster.prepared.fitted source.writerFresh (ctor := x.ctor)
  let out : PostedLiteral :=
    ⟨x,q,x.writer.source,x.writer.implOrdinal,x.writer.mark.span.startByte,
      (raw p.scheme).equations.length,x.writer.id,x.ctor⟩
  refine ⟨p,ss,out,roster,exactRoster,?_,sameChild,
    ⟨source,rfl,⟨rfl,rfl⟩,source.writerByte,rfl,rfl,writeAddr,fits,?_,rfl⟩⟩
  · simp [writeAndRead,inputs,roster,writeAddr,out,literalRow,overwriteLiteral,readNullary,nominal]
  · simp [out,readNullary,overwriteLiteral,nominal]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
