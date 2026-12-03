import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PacketPositive609

/-! A file-first, exact comparison against the output of the original
physical post-write readers. No external Packet is a certification input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Childless Packet609 PostOutput

open CommonRoleOutermostResolver (Dictionary)

mutual
  def decideDictionary : (a b : Dictionary) → Decidable (a = b)
    | .node k xs, .node l ys =>
      match decEq k l, decideDictionaryList xs ys with
      | isTrue h, isTrue hs => isTrue (by cases h; cases hs; rfl)
      | isFalse h, _ => isFalse (fun e => h (Dictionary.node.inj e).1)
      | _, isFalse hs => isFalse (fun e => hs (Dictionary.node.inj e).2)
  termination_by a _ => sizeOf a
  decreasing_by simp_wf; omega

  def decideDictionaryList : (a b : List Dictionary) → Decidable (a = b)
    | [], [] => isTrue rfl
    | [], _::_ => isFalse (by intro h; contradiction)
    | _::_, [] => isFalse (by intro h; contradiction)
    | x::xs, y::ys =>
      match decideDictionary x y, decideDictionaryList xs ys with
      | isTrue h, isTrue hs => isTrue (by cases h; cases hs; rfl)
      | isFalse h, _ => isFalse (fun e => h (List.cons.inj e).1)
      | _, isFalse hs => isFalse (fun e => hs (List.cons.inj e).2)
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf <;> omega
end

instance : DecidableEq Dictionary := decideDictionary
deriving instance DecidableEq for Report
deriving instance DecidableEq for Wire
deriving instance DecidableEq for I116.FileWire

/-- The written occurrence supplies the call range, rather than a
caller-provided location or another copy of the same call. -/
def reportAt (anchor : SurfaceA1Goal570.Located Stmt) (c : Call) (s : Pick) (a : After) : Report :=
  ⟨c.span anchor.span,sourceDict s,s.root.declaration.rhsSpan s.root.span,
    s.child.map (fun x => x.declaration.rhsSpan x.span),a.steps⟩

theorem reportAt_is_exact {f : File} {q : Nat} {c : Call} {s : Pick} {a : After}
    {anchor : SurfaceA1Goal570.Located Stmt} (hit : f.rows[q]? = some anchor) :
    I116.ExactAuthoredReport f q c s a (reportAt anchor c s a) :=
  ⟨rfl,rfl,⟨anchor,hit,rfl⟩,rfl,rfl⟩

theorem exact_reports_for_one_outcome_and_occurrence_agree
    {f : File} {q : Nat} {c : Call} {s : Pick} {a : After} {r r' : Report}
    (left : I116.ExactAuthoredReport f q c s a r)
    (right : I116.ExactAuthoredReport f q c s a r') : r = r' := by
  obtain ⟨ld,ls,⟨x,hx,lc⟩,lr,lb⟩ := left
  obtain ⟨rd,rs,⟨y,hy,rc⟩,rr,rb⟩ := right
  have h := Option.some.inj (hx.symm.trans hy)
  subst y
  cases r
  cases r'
  simp_all

/-- Match an actual no-child result or a genuine ground release, never
the success flag of a supplied report, and never a raw caller Packet. -/
def pairFromTickets (b : ByteArray) (f : File) (q : Nat) : Option (Report × I116.FileWire) := do
  let anchor ← f.rows[q]?
  let .call c := anchor.value | none
  match readChildlessTicket b q, readReleaseTicket b q with
  | some t, none =>
      some (reportAt anchor c ⟨t.root,none⟩ t.after,wireOfChildlessTicket f c t)
  | none, some t =>
      some (reportAt anchor c t.pick t.after,wireFromTicket f c t)
  | _, _ => none

/-- Original bytes plus occurrence are the only certification source.
The supplied report and wire are checked field by field, by decidable
structural equality. The fallback never accepts a partial release. -/
def checkOriginalBytes (b : ByteArray) (q : Nat) (r : Report) (w : I116.FileWire) : Bool :=
  match lowerOriginalPacket b q with
  | none => false
  | some p => decide (pairFromTickets b p.original q = some (r,w))

def runner : I116.FileRunner :=
  ⟨fun f q => lowerOriginalPacket f.text.toByteArray q,
    fun p r w => decide (pairFromTickets p.original.text.toByteArray p.original p.occurrence = some (r,w))⟩

def ExactPhysicalFileEvidence (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Packet) (r : Report) (w : I116.FileWire) : Prop :=
  I116.ExactFileEvidence f q c p r w ∧ OriginalPhysicalWire b f q c w

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Canonical610
