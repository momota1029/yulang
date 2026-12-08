import Yulang.I145EmitterReceiptC697

/-! The two named I-145 family cases now pass the same traversal. The
explicit expected shapes below are regression oracles only: no fixture
types, receipts or models are arguments to the traversal. -/
namespace Yulang.I145.C697.Emitter.Controls

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I144
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C692.NestedInhabitation (closedArg handled)
open Yulang.I143.C679.LetEta (comp_refl pure)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Clamp (upper_right clamp_fixed)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)
open Yulang.I143.C689
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def center : Ty 1 := .var (centerName 0)
def upper : Ty 1 := .inter (.var (localName 0)) center
def operation : Row 1 := .var (.operation 71)

def sendCode : Code 1 :=
  .pure (.arrow upper .empty center operation)

def recordCode : Code 1 :=
  .pure (.arrow upper .empty (.pair (.pair
    (.record 17 (.base .int) .exactEmpty) (.record 17 (.base .bool) .exactEmpty)) center) operation)

def localId : Ty 1 :=
  .arrow (.var (localName 2)) (.var (localName 2)) (.var (localName 2)) (.var (localName 2))

def escapingCode : Code 1 :=
  .pure (.arrow upper .empty (.pair localId center) operation)

theorem send_actual_code :
    preview C690.Controls.send.table C690.Controls.send.ast = some sendCode := rfl

theorem record_actual_code :
    preview C693.Structural.RecordGap.raw.table C693.Structural.RecordGap.raw.ast = some recordCode := rfl

theorem escaping_actual_code :
    preview C692.PolyControls.escapingInput.table C692.PolyControls.escapingInput.ast = some escapingCode := rfl

def rawDomain (v : Fin 1 → Common.Ty) (p : Nat → Computation) : Computation :=
  pure (.inter (p 0).1 (v 0))

theorem emitted_up_of_domain (v : Fin 1 → Common.Ty) (p : Nat → Computation) (a : Computation) :
    Comp.le Common.model (fnValue (closedArg v) a Common.rowEmpty) (fnValue (rawDomain v p) a Common.rowEmpty) :=
  (arrow_le _ _ _ _ _ _).mpr
    ⟨⟨upper_right _ _,Common.rowLe_refl _⟩,comp_refl _,Common.rowLe_refl _⟩

theorem emitted_down_of_fixed_domain (v : Fin 1 → Common.Ty) (p : Nat → Computation)
    (fits : (p 0).1 = v 0) (a : Computation) :
    Comp.le Common.model (fnValue (rawDomain v p) a Common.rowEmpty) (fnValue (closedArg v) a Common.rowEmpty) := by
  apply (arrow_le _ _ _ _ _ _).mpr
  refine ⟨⟨?_,Common.rowLe_refl _⟩,comp_refl _,Common.rowLe_refl _⟩
  change Common.Subtype (v 0) (.inter (p 0).1 (v 0))
  rw [fits]
  exact (clamp_fixed (Common.subtype_refl (v 0))).2

def fill (v : Fin 1 → Common.Ty) (r : Computation) : Nat → Computation :=
  fun j => if j = 2 then r else closedArg v

theorem record_eval (v : Fin 1 → Common.Ty) (p : Nat → Computation) :
    recordCode.eval Common.model (decode v p) =
    fnValue (rawDomain v p) (Yulang.I145.C696.Readback.RecordGap.bodyValue v) Common.rowEmpty := by
  change (Common.arrow _ _ _ _,_) = (Common.arrow _ _ _ _,_)
  congr 1
  apply congrArg (Common.arrow (.inter (p 0).1 (v 0)) Common.rowEmpty _)
  change (CommonSignedRows.commonAlgebra 1).head 71 =
    (Yulang.I145.C696.Readback.RecordGap.bodyValue v).2
  funext x
  apply propext
  exact ⟨fun h => .inr h,fun h => h.elim (fun hv => hv.elim False.elim False.elim) id⟩

theorem escape_eval (v : Fin 1 → Common.Ty) (p : Nat → Computation) :
    escapingCode.eval Common.model (decode v p) =
    fnValue (rawDomain v p) (Yulang.I145.C696.Readback.Escaping.bodyVal v (p 2)) Common.rowEmpty := by
  change (Common.arrow _ _ _ _,_) = (Common.arrow _ _ _ _,_)
  congr 1
  apply congrArg (Common.arrow (.inter (p 0).1 (v 0)) Common.rowEmpty _)
  change (CommonSignedRows.commonAlgebra 1).head 71 =
    (Yulang.I145.C696.Readback.Escaping.bodyVal v (p 2)).2
  funext x
  exact propext ⟨fun h => .inr h,fun h => h.elim False.elim id⟩

theorem send_eval (v : Fin 1 → Common.Ty) (p : Nat → Computation) :
    sendCode.eval Common.model (decode v p) =
    fnValue (rawDomain v p) (handled v) Common.rowEmpty := rfl

def namedReadRecord : Receipt 1 :=
  (read C693.Structural.RecordGap.raw).get (by rfl)

def namedReadEscape : Receipt 1 :=
  (read C692.PolyControls.escapingInput).get (by rfl)

def namedReadSend : Receipt 1 :=
  (read C690.Controls.send).get (by rfl)

theorem record_receipt_model (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed C693.Structural.RecordGap.program v out ↔ namedReadRecord.Up v out := by
  rw [read_models _ _ _ record_actual_code (show read _ = some namedReadRecord from rfl)]
  rw [Yulang.I145.C696.Readback.captured_record_uses_normal_code]
  simp only [cleanCode_eval,record_eval]
  change Comp.le Common.model (fnValue (closedArg v) (Yulang.I145.C696.Readback.RecordGap.bodyValue v) Common.rowEmpty) out ↔ _
  constructor
  · intro main
    exact ⟨fill v (closedArg v),
      C690.FamilySemantics.le_trans _ _ _ (emitted_down_of_fixed_domain v _ rfl _) main⟩
  · rintro ⟨p,compiled⟩
    exact C690.FamilySemantics.le_trans _ _ _ (emitted_up_of_domain v p _) compiled

theorem escape_receipt_model (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed C692.PolyControls.escaping v out ↔ namedReadEscape.Up v out := by
  rw [read_models _ _ _ escaping_actual_code (show read _ = some namedReadEscape from rfl)]
  rw [Yulang.I145.C696.Readback.escaped_identity_uses_normal_code]
  simp only [cleanCode_eval,escape_eval]
  change (∃ a, Comp.le Common.model (fnValue (closedArg v)
      (Yulang.I145.C696.Readback.Escaping.bodyVal v a) Common.rowEmpty) out) ↔ _
  constructor
  · rintro ⟨chosen,main⟩
    exact ⟨fill v chosen,C690.FamilySemantics.le_trans _ _ _
      (emitted_down_of_fixed_domain v _ rfl _) main⟩
  · rintro ⟨p,compiled⟩
    exact ⟨p 2,C690.FamilySemantics.le_trans _ _ _ (emitted_up_of_domain v p _) compiled⟩

theorem send_receipt_model (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) C690.Controls.send) v out ↔ namedReadSend.Up v out := by
  rw [read_models _ _ _ send_actual_code (show read _ = some namedReadSend from rfl)]
  simp only [send_eval]
  change CommonEffectRecursiveSource.Typing [Yulang.I143.C687.FixedSend.sig 71 (v 0)] []
    Yulang.I143.C687.FixedSend.lambda out ↔ _
  rw [Yulang.I143.C687.FixedSend.semantic_minimum]
  constructor
  · intro main
    exact ⟨fill v (closedArg v),C690.FamilySemantics.le_trans _ _ _
      (emitted_down_of_fixed_domain v _ rfl _) main⟩
  · rintro ⟨p,compiled⟩
    exact C690.FamilySemantics.le_trans _ _ _ (emitted_up_of_domain v p _) compiled

theorem actual_and_readback (i : SymbolicEntry.Input n) (code : Receipt n)
    (seen : read i = some code) (inside : F (Program.family (s := 1) i))
    (valid : ∀ v out, Typed (Program.family (s := 1) i) v out ↔ code.Up v out) :
    ∃ r, readActual i = .candidate r code ∧ C695.FamilyHandoff.start i = .deferred r.before ∧
      ∀ v out, (r.before.Holds v out ↔ code.Up v out) ∧ (r.plan.Up v out ↔ code.Up v out) := by
  obtain ⟨r,h,orig,_⟩ := C695.FamilyHandoff.fixed_family i inside
  exact ⟨r,attach i r h code seen,orig,fun v out => (actual_comparison i r h code v out (valid v out)).2⟩

theorem record_exact_actual :
    ∃ r, readActual C693.Structural.RecordGap.raw = .candidate r namedReadRecord ∧
      C695.FamilyHandoff.start C693.Structural.RecordGap.raw = .deferred r.before ∧
      ∀ v out, (r.before.Holds v out ↔ namedReadRecord.Up v out) ∧
        (r.plan.Up v out ↔ namedReadRecord.Up v out) :=
  actual_and_readback _ namedReadRecord rfl C693.Structural.RecordGap.gap_inside.1 record_receipt_model

theorem escaping_exact_actual :
    ∃ r, readActual C692.PolyControls.escapingInput = .candidate r namedReadEscape ∧
      C695.FamilyHandoff.start C692.PolyControls.escapingInput = .deferred r.before ∧
      ∀ v out, (r.before.Holds v out ↔ namedReadEscape.Up v out) ∧
        (r.plan.Up v out ↔ namedReadEscape.Up v out) :=
  actual_and_readback _ namedReadEscape rfl C692.PolyControls.escaping_in_F escape_receipt_model

theorem send_exact_actual :
    ∃ r, readActual C690.Controls.send = .candidate r namedReadSend ∧
      C695.FamilyHandoff.start C690.Controls.send = .deferred r.before ∧
      ∀ v out, (r.before.Holds v out ↔ namedReadSend.Up v out) ∧
        (r.plan.Up v out ↔ namedReadSend.Up v out) :=
  actual_and_readback _ namedReadSend rfl (by decide +kernel) send_receipt_model

end Yulang.I145.C697.Emitter.Controls
