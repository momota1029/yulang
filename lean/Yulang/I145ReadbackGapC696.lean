import Yulang.I145FragmentControlsC696
import Yulang.I144FamilyHandoffProofC695

namespace Yulang.I145.C696.Readback
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Typed Valuation)
open Yulang.I143.C689
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open CommonFinite (producerLeAt_iff_probe ProbeAt)

inductive PairTail : Expr s → Prop where
  | pair (a b : Expr s) : PairTail (.pair a b)
  | letE (a : Expr s) (body : PairTail b) : PairTail (.letE a b)

theorem pair_tail_below {e : Expr s} (tail : PairTail e)
    (S : List SemanticSignature) (Γ : List (Binding s)) (out : Computation)
    (typed : Typing S Γ e out) :
    ∃ a b, Common.Subtype (Common.pair a b) out.1 := by
  induction tail generalizing Γ out with
  | pair a b =>
    obtain ⟨x,y,_,_,below⟩ := (Typing.pair_iff S Γ a b out).mp typed
    exact ⟨x.1,y.1,below.1⟩
  | letE a h ih =>
    cases typed with
    | letValue _ _ body => exact ih _ _ body
    | letComputed _ body below =>
      obtain ⟨x,y,smaller⟩ := ih _ _ body
      exact ⟨x,y,Common.subtype_trans smaller below.1⟩

theorem pair_never_base (a b : Common.Ty) (leaf : Inference.Base) :
    ¬ Common.Subtype (Common.pair a b) (.base leaf) := by
  intro impossible
  let env : CommonFinite.Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have yes : ProbeAt Common.rowLe 0 env (Common.observeTy 0 (.base leaf)) (.base leaf) := rfl
  exact (producerLeAt_iff_probe 0 _ _).mp (impossible 0 0) env _ yes

theorem arrow_into_base_result_impossible {body : Expr s} (tail : PairTail body)
    (S : List SemanticSignature) (Γ : List (Binding s)) (leaf : Inference.Base)
    (dom : Common.Ty) (ar rr now : Common.Row) :
    ¬ Typing S Γ (.lam body) (Common.arrow dom ar (.base leaf) rr,now) := by
  intro w
  obtain ⟨a,b,bodyT,above⟩ := (Typing.lam_iff S Γ body _).mp w
  obtain ⟨x,y,h⟩ := pair_tail_below tail _ _ _ bodyT
  have stronger := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp above.1
  exact pair_never_base x y leaf (Common.subtype_trans h stronger.2.2.1)

def boolCenter (_ : Fin n) : Common.Ty := .base .bool

theorem escaping_not_legacy_signature (sig : OuterSymbolic.Signature 1) :
    ¬ Typed C692.PolyControls.escaping boolCenter (sig.interpret boolCenter).numeric := by
  apply arrow_into_base_result_impossible
  exact .letE _ (.pair _ _)

theorem captured_record_not_legacy_signature (sig : OuterSymbolic.Signature 1) :
    ¬ Typed C693.Structural.RecordGap.program boolCenter (sig.interpret boolCenter).numeric := by
  apply arrow_into_base_result_impossible
  exact .letE _ (.letE _ (.pair _ _))

theorem existing_signature_is_not_general_readback :
    (∃ out, Typed C693.Structural.RecordGap.program boolCenter out) ∧
    (∃ r, C695.FamilyHandoff.Joined C693.Structural.RecordGap.program = .resumed r ∧
      ∀ v out, Typed C693.Structural.RecordGap.program v out ↔ r.plan.Up v out) ∧
    (∀ sig : OuterSymbolic.Signature 1,
      ¬ Typed C693.Structural.RecordGap.program boolCenter (sig.interpret boolCenter).numeric) := by
  have inside := (contained Controls.stipulated_family.2.2)
  obtain ⟨r,actual,_,exact⟩ := C695.FamilyHandoff.fixed_family (s := 1)
    C693.Structural.RecordGap.raw inside
  exact ⟨C693.Structural.RecordGap.typed_at_all_centers boolCenter,
    ⟨r,actual,exact⟩,captured_record_not_legacy_signature⟩

theorem legacy_record_pending :
    OuterSymbolic.infer (s := 1) (.family C693.Structural.RecordGap.raw) =
      .pendingFamily C693.Structural.RecordGap.raw := rfl

theorem send_public_control :
    ∃ p, OuterSymbolic.infer (s := 1) (.family C690.Controls.send) = .symbolic p :=
  ⟨_,rfl⟩

end Yulang.I145.C696.Readback
