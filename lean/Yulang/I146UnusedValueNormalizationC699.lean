import Yulang.I146ClosedWitnessProbeC699

/-! Checked normalization of a genuinely unused pure closure. It does
not choose a public type for the discarded closure. The binder is kept
at the same index, all declaration identities/permissions are preserved,
and all original source outcomes are recovered in both directions. -/
namespace Yulang.I146.C699.Local.Lexical

open CommonEffectRequestGeneration (Declarations Computation)
open CommonEffectRecursiveSource (Typing Binding BindingTyping)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C699.Local.Monomorphic (count)
open Yulang.I146.C699.Local.GroundScope (signatures)
open Yulang.I146.C698.Shared.Assembly (unused_value_with_body_models)
open Yulang.I143.C679.LetEta (comp_refl)

def normalize (table : Declarations Empty) : Resolved s → Resolved s
  | .var n => .var n
  | .lit c => .lit c
  | .lam t => .lam (normalize table t)
  | .app a b => .app (normalize table a) (normalize table b)
  | .letE a b =>
    if count 0 b == 0 && witnessClosed table a then .letE (.lit .unit) (normalize table b)
    else .letE (normalize table a) (normalize table b)
  | .branch a b c => .branch (normalize table a) (normalize table b) (normalize table c)
  | .pair a b => .pair (normalize table a) (normalize table b)
  | .fst a => .fst (normalize table a)
  | .snd a => .snd (normalize table a)
  | .emptyRecord => .emptyRecord
  | .record tag a b => .record tag (normalize table a) (normalize table b)
  | .field tag a => .field tag (normalize table a)
  | .variant tag a => .variant tag (normalize table a)
  | .request op a => .request op (normalize table a)
  | .boundary b a => .boundary b (normalize table a)
  | .handler p o a b c => .handler p o (normalize table a) (normalize table b) (normalize table c)

theorem value_shape_preserved (table : Declarations Empty) (t : Resolved s) :
    (normalize table t).embed.isValue = t.embed.isValue := by
  induction t <;> try rfl
  case letE a b ha hb =>
    unfold normalize
    split <;> rfl
  all_goals simp [normalize,Resolved.embed,CommonEffectRecursiveSource.Expr.isValue, *]

theorem poly_change_rhs (table : Declarations Empty) (Γ : List (Binding s))
    (old new body : Resolved s)
    (same : ∀ out, Typing (signatures table) Γ old.embed out ↔ Typing (signatures table) Γ new.embed out)
    (out : Computation) :
    Typing (signatures table) (.poly old.embed Γ :: Γ) body.embed out ↔
      Typing (signatures table) (.poly new.embed Γ :: Γ) body.embed out := by
  have h (w : Computation) : BindingTyping (signatures table) (.poly old.embed Γ) w ↔
      BindingTyping (signatures table) (.poly new.embed Γ) w := by
    rw [BindingTyping.poly_iff,BindingTyping.poly_iff,same]
  constructor
  · apply typing_respects _ body _ _ (push (fun w => (h w).mp) (fun _ _ _ t => t))
  · apply typing_respects _ body _ _ (push (fun w => (h w).mpr) (fun _ _ _ t => t))

theorem unused_closed_let_exact (table : Declarations Empty) (Γ : List (Binding s))
    (v b : Resolved s) (unused : count 0 b = 0) (closed : witnessClosed table v = true)
    (out : Computation) :
    Typing (signatures table) Γ (.letE v.embed b.embed) out ↔
      Typing (signatures table) Γ (.letE (.lit .unit) b.embed) out := by
  obtain ⟨type,proved⟩ := actual_closed_witness table v closed Γ
  have old : Typing (signatures table) Γ (.letE v.embed b.embed) out ↔
      Typing (signatures table) (.poly v.embed Γ :: Γ) b.embed out :=
    unused_value_with_body_models _ _ _ _
      (imported_witness_is_value table v closed) (imported_witness_can_purify table v closed Γ)
      ⟨_,proved⟩ out
  have unit : Typing (signatures table) Γ (.letE (.lit .unit) b.embed) out ↔
      Typing (signatures table) (.poly (.lit .unit) Γ :: Γ) b.embed out := by
    refine unused_value_with_body_models _ _ _ _ rfl ?_ ⟨_,Typing.lit (comp_refl _)⟩ out
    intro c typed
    cases typed with
    | lit floor => exact .lit ⟨floor.1,Common.rowEmpty_le _⟩
  exact old.trans ((unused_binding_can_change _ b Γ _ _ unused out).trans unit.symm)

theorem replace_let_constructors (table : Declarations Empty) (Γ : List (Binding s))
    (old new a b : Resolved s)
    (sameVal : old.embed.isValue = new.embed.isValue)
    (sameRhs : ∀ out, Typing (signatures table) Γ old.embed out ↔ Typing (signatures table) Γ new.embed out)
    (sameBody : ∀ Δ out, Typing (signatures table) Δ a.embed out ↔ Typing (signatures table) Δ b.embed out)
    (out : Computation) :
    Typing (signatures table) Γ (.letE old.embed a.embed) out ↔
      Typing (signatures table) Γ (.letE new.embed b.embed) out := by
  by_cases oldValue : old.embed.isValue = true
  · have newValue : new.embed.isValue = true := sameVal.symm.trans oldValue
    rw [Typing.letValue_iff _ _ _ _ _ oldValue,Typing.letValue_iff _ _ _ _ _ newValue]
    constructor
    · rintro (⟨⟨v,h⟩,body⟩ | ⟨x,y,rhs,body,up⟩)
      · exact .inl ⟨⟨v,(sameRhs _).mp h⟩,
          (sameBody _ _).mp ((poly_change_rhs table Γ old new a sameRhs out).mp body)⟩
      · exact .inr ⟨x,y,(sameRhs _).mp rhs,(sameBody _ _).mp body,up⟩
    · rintro (⟨⟨v,h⟩,body⟩ | ⟨x,y,rhs,body,up⟩)
      · exact .inl ⟨⟨v,(sameRhs _).mpr h⟩,
          (poly_change_rhs table Γ old new a sameRhs out).mpr ((sameBody _ _).mpr body)⟩
      · exact .inr ⟨x,y,(sameRhs _).mpr rhs,(sameBody _ _).mpr body,up⟩
  · have h : old.embed.isValue = false := Bool.eq_false_iff.mpr oldValue
    have k : new.embed.isValue = false := sameVal.symm.trans h
    rw [Typing.letComputed_iff _ _ _ _ _ h,Typing.letComputed_iff _ _ _ _ _ k]
    exact ⟨fun ⟨x,y,rhs,body,up⟩ => ⟨x,y,(sameRhs _).mp rhs,(sameBody _ _).mp body,up⟩,
      fun ⟨x,y,rhs,body,up⟩ => ⟨x,y,(sameRhs _).mpr rhs,(sameBody _ _).mpr body,up⟩⟩

set_option maxHeartbeats 5500000

theorem normalization_preserves_source (table : Declarations Empty) (t : Resolved s) :
    ∀ Γ out, Typing (signatures table) Γ t.embed out ↔
      Typing (signatures table) Γ (normalize table t).embed out := by
  induction t with
  | letE a b ha hb =>
    intro Γ out
    unfold normalize
    split
    · rename_i permitted
      obtain ⟨count0,witness⟩ := Bool.and_eq_true_iff.mp permitted
      change Typing _ _ (.letE a.embed b.embed) out ↔
        Typing _ _ (.letE (.lit .unit) (normalize table b).embed) out
      refine (unused_closed_let_exact table Γ a b (eq_of_beq count0) witness out).trans ?_
      exact replace_let_constructors table Γ (.lit .unit) (.lit .unit) b (normalize table b)
        rfl (fun _ => Iff.rfl) hb out
    · exact replace_let_constructors table Γ a (normalize table a) b (normalize table b)
        (value_shape_preserved table a).symm (ha Γ) hb out
  | lam a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.lam_iff,ha]
  | app a b ha hb =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.app_iff,ha,hb]
  | pair a b ha hb =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.pair_iff,ha,hb]
  | fst a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.fst_iff,ha]
  | snd a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.snd_iff,ha]
  | field k a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.field_iff,ha]
  | record k a b ha hb =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.record_iff,ha,hb]
  | variant k a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.variant_iff,ha]
  | branch a b c ha hb hc =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.branch_iff,ha,hb,hc]
  | request op a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.request_iff,ha]
  | boundary b a ha =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.boundary_iff,ha]
  | handler p op a b c ha hb hc =>
    intro Γ out
    simp only [normalize,Resolved.embed,Typing.handler_iff,ha,hb,hc]
  | var _ | lit _ | emptyRecord => exact fun _ _ => Iff.rfl

end Yulang.I146.C699.Local.Lexical
