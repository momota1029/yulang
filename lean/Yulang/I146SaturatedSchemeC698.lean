import Yulang.I146CallHandlerModelsC698

/-! One shared tail is enough even when ordinary source typing permits
an effectful *evaluation* of the callback in addition to effects of its
call. This is a saturation at contravariant ports, not a test requiring
the annotated operation to be present. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration (Comp CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation Permission)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open Common CommonSignedRows
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Emitter (join_idem)
open Yulang.I145.C697.Tail (allHandled residual_iff_join)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)

def saturated (keys : List Nat) (X : Computation) (value : Ty) (b : Inference.Base) (tail : Row) : Computation :=
  let h := rowJoin (allHandled keys) tail
  fnValue (fnValue X (value,h) h) (.union value (.base b),tail) rowEmpty

theorem lambda_relay_models {S : List SemanticSignature} {Γ : List (Binding s)}
    {payload : Expr s} (X : Computation) (permission : Permission) (index : Nat)
    (signature : SemanticSignature) (look : S[index]? = some signature)
    (allowed : permission.allows signature.key = true)
    (arg : ∀ f, Minimum S (.mono f :: Γ) payload X) (b : Inference.Base) (out : Computation) :
    Typing S Γ (.lam (.handler permission index (.app (.var 0) payload) (.var 0) (.lit b))) out ↔
      ∃ v tail, Comp.le model (saturated [signature.key] X v b tail) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨f,returned,inside,arrow⟩
    obtain ⟨a,applied,branch⟩ := (return_relay_handler (F := f) permission index signature look allowed
      (fun _ => mono_var rfl) (arg f) b _).mp inside
    let tail := commonResidual [signature.key] (rowJoin f.2 a.2)
    let h := rowJoin (allHandled [signature.key]) tail
    have satBound : rowLe (rowJoin f.2 a.2) h :=
      (residual_iff_join [signature.key] _ _).mp (rowLe_refl _)
    have fBelow : Comp.le model f (fnValue X (a.1,h) h) := by
      refine ⟨Common.subtype_trans applied ?_,fun j seen => satBound j (.inl seen)⟩
      exact ((arrow_le X a X (a.1,h) rowEmpty rowEmpty).mpr
        ⟨comp_refl _,⟨subtype_refl _,fun j seen => satBound j (.inr seen)⟩,rowLe_refl _⟩).1
    have enlarges : Comp.le model (saturated [signature.key] X a.1 b tail) (fnValue f returned rowEmpty) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨fBelow,branch,rowLe_refl _⟩
    exact ⟨a.1,tail,le_trans _ _ _ enlarges arrow⟩
  · rintro ⟨v,tail,under⟩
    let h := rowJoin (allHandled [signature.key]) tail
    let f := fnValue X (v,h) h
    let r : Computation := (.union v (.base b),tail)
    have residualFit : rowLe (commonResidual [signature.key] (rowJoin h h)) tail := by
      rw [join_idem]
      exact ((residual_iff_join [signature.key] h tail).mpr (rowLe_refl _))
    refine ⟨f,r,(return_relay_handler (F := f) permission index signature look allowed
      (fun _ => mono_var rfl) (arg f) b _).mpr ⟨(v,h),subtype_refl _,subtype_refl _,residualFit⟩,under⟩

def saturatedCode (keys : List Nat) (X : CompTerm (Name α)) (value tail : α)
    (b : Inference.Base) : CompTerm (Name α) :=
  let output : RowTerm (Name α) := .var (.param tail)
  let visible := extend keys output
  let v : TyTerm (Name α) := .var (.param value)
  .pure (.arrow (.arrow X.ty X.row v visible) visible (.union v (.base b)) output)

theorem saturated_code_eval (keys : List Nat) (X : CompTerm (Name α)) (value tail : α)
    (b : Inference.Base) (arity : Nat) (p : α → Computation) :
    (saturatedCode keys X value tail b).eval model (decode arity p) =
      saturated keys (X.eval model (decode arity p)) (p value).1 b (p tail).2 := by
  let h := (extend keys (.var (.param tail))).eval model (decode arity p)
  change fnValue (fnValue (X.eval model (decode arity p)) ((p value).1,h) h)
    (.union (p value).1 (.base b),(p tail).2) rowEmpty = _
  unfold h
  rw [extend_eval]
  rfl

theorem checked_saturated_quantifiers (keys : List Nat) (b : Inference.Base) (rd : Readback Bool)
    (h : checked keys (saturatedCode keys (.pure (.base .unit)) false true b) = some rd)
    (arity : Nat) (out : Computation) :
    (∃ val tail, Comp.le model (saturated keys (.base .unit,rowEmpty) val b tail) out) ↔
      ∃ env : Bool → Computation, rd.Up arity env out := by
  have read := (checked_contract keys _ rd h).2.2
  constructor
  · rintro ⟨val,tail,okay⟩
    let env : Bool → Computation
      | false => (val,rowEmpty)
      | true => (.bottom,tail)
    refine ⟨env,(read arity env _).mpr ?_⟩
    rw [saturated_code_eval]
    exact okay
  · rintro ⟨env,okay⟩
    have got := (read arity env _).mp okay
    rw [saturated_code_eval] at got
    exact ⟨(env false).1,(env true).2,got⟩

end Yulang.I146.C698.Shared
