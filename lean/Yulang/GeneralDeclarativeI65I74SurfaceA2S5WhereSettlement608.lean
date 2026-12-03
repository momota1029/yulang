import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputClaim607

/-! Original single-clause post-write settlement, not a graph write. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (key)
open CommonNominalFullCarrier (nominal)

inductive WhereValue where
  | equalClosed (ctor : Nat)
  | capture (binder ctor : Nat)
  deriving DecidableEq, Repr

def WhereValue.lookup : WhereValue → Nat → Option Nat
  | .equalClosed _,_ => none
  | .capture key ctor,i => if i = key then some ctor else none

def settleReadback : OutputReadback → Option WhereValue
  | .closed _ expected true => some (.equalClosed expected)
  | .closed _ _ false => none
  | .pendingCapture binder written => some (.capture binder written)

def readSettlement (b : ByteArray) (q : Nat) : Option (PostedLiteral × WhereValue) := do
  let (x,r) ← readAfterWrite b q
  let value ← settleReadback r
  return (x,value)

def ExactWhereValue (f : File) (p : Prepared) (x : PostedLiteral)
    (w : Where) : WhereValue → Prop
  | .equalClosed ctor =>
    (∃ n i, w.expected = .named n ∧ S3.EnumAt f n i ∧ ctor = key i) ∧
    (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
      nominal ctor [] ∧ (∀ k, (WhereValue.equalClosed ctor).lookup k = none)
  | .capture binder ctor =>
    (∃ n, w.expected = .outVar n) ∧ binder = key x.input.child.demand.parent.implOwner + 1 ∧
    (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
      nominal ctor [] ∧ ∀ k, (WhereValue.capture binder ctor).lookup k = some ctor ↔ k = binder

structure ExactSettlement (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (x : PostedLiteral) (value : WhereValue) : Prop where
  written : ExactPostedLiteral b f q c p x
  clause : ∃ w row cl, WrittenDemand b f q c p x.input.child.demand w ∧
    p.declarations[x.input.child.demand.parent.ordinal]? = some row ∧
    row.declaration.requirements = [cl] ∧ cl.id = x.input.child.demand.clauseByte ∧
    cl.outputs = [x.input.expected] ∧ x.input.expected.id = x.input.child.demand.outputByte ∧
    x.input.whereSite.mark.span.startByte = x.input.child.demand.outputByte ∧
    ExactWhereValue f p x w value

/-- Conditional only on the original authored call and the independently
computed sole ordinary child. The mismatching branch is included. -/
def ScopedOriginalPostWhere608 : Prop :=
  ∀ b f q c child, AuthoredFile b f → CallAt f q c →
    PreHead.Ground.readSoleOrdinaryChild b q = some child →
    ∃ p ss x r, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readAfterWrite b q = some (x,r) ∧ x.input.child = child ∧
      ExactPostedLiteral b f q c p x ∧ ExactOutputReadback f p x r ∧
      match settleReadback r with
      | none => readSettlement b q = none ∧ ∃ a e, r = .closed a e false
      | some v => readSettlement b q = some (x,v) ∧ ExactSettlement b f q c p x v

private theorem capture_lookup_is_exact (b ctor k : Nat) :
    (WhereValue.capture b ctor).lookup k = some ctor ↔ k = b := by
  by_cases h : k = b <;> simp [WhereValue.lookup,h]

theorem exact_child_post_write_discharges_only_its_written_where
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared}
    {x : PostedLiteral} {r : OutputReadback} {v : WhereValue}
    (written : ExactPostedLiteral b f q c p x)
    (meaning : ExactOutputReadback f p x r)
    (found : settleReadback r = some v) : ExactSettlement b f q c p x v := by
  obtain ⟨w,row,cl,demand,rowAt,requirements,outputs,piece⟩ := written.source.clause
  have originalDemand := demand
  obtain ⟨other,pre,_,_,_,_,_,_,cl',out',_,_,require',clauseId,output',outId⟩ := originalDemand
  have rowEq : other = row := Option.some.inj (pre.sameTypedRow.symm.trans rowAt)
  subst other
  have eqCl : cl = cl' := (List.cons.inj (requirements.symm.trans require')).1
  subst cl'
  have eqOut : x.input.expected = out' := (List.cons.inj (outputs.symm.trans output')).1
  subst out'
  refine ⟨written, w,row,cl,demand,rowAt,requirements,clauseId,outputs,outId,
    written.source.whereByte.trans outId,?_⟩
  cases r with
  | closed a e test =>
    cases test with
    | false => simp [settleReadback] at found
    | true =>
      simp only [settleReadback,Option.some.injEq] at found
      subst v
      obtain ⟨_,rhsShape,agrees⟩ := meaning
      cases source : w.expected with
      | outVar n => simp [S3.WrittenPiece,source,rhsShape] at piece
      | named n =>
        rw [source] at piece
        obtain ⟨i,loc,shape⟩ := piece
        have same : e = key i := GeneralDeclarationPatterns.Pattern.app.inj (rhsShape.symm.trans shape) |>.1
        exact ⟨⟨n,i,source,loc,same⟩,agrees.mp rfl,fun _ => rfl⟩
  | pendingCapture k ctor =>
    simp only [settleReadback,Option.some.injEq] at found
    subst v
    obtain ⟨observed,keyIs,rhsShape⟩ := meaning
    cases source : w.expected with
    | named n =>
      rw [source] at piece
      obtain ⟨_,_,shape⟩ := piece
      rw [shape] at rhsShape
      contradiction
    | outVar n =>
      refine ⟨⟨n,source⟩,keyIs,?_,capture_lookup_is_exact k ctor⟩
      simp [overwriteLiteral,observed,written.literal] <;> rfl

theorem unchanged_scoped_original_post_where_holds : ScopedOriginalPostWhere608 := by
  intro b f q c child auth call ran
  obtain ⟨p,ss,x,r,roster,exactRoster,back,sameChild,written,meaning⟩ :=
    original_call_compares_only_its_actual_post_write_value auth call ran
  refine ⟨p,ss,x,r,roster,exactRoster,back,sameChild,written,meaning,?_⟩
  cases h : settleReadback r with
  | none =>
    refine ⟨by simp [readSettlement,back,h],?_⟩
    cases r with
    | closed a e test =>
      cases test with
      | false => exact ⟨a,e,rfl⟩
      | true => simp [settleReadback] at h
    | pendingCapture k ctor => simp [settleReadback] at h
  | some v =>
    exact ⟨by simp [readSettlement,back,h],
      exact_child_post_write_discharges_only_its_written_where written meaning h⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
