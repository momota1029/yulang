import Yulang.I144GenericEffectC693

namespace Yulang.I144.C693.GenericFamily
open CommonEffectRecursiveSource (Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688

def pureValue : Resolved s → Bool
  | .lit _ | .emptyRecord | .lam _ => true
  | .variant _ t => pureValue t
  | .pair a b | .record _ a b => pureValue a && pureValue b
  | _ => false

theorem pureValue_has_value_shape (t : Resolved s) (h : pureValue t = true) :
    t.embed.isValue = true := by
  induction t with
  | lit | emptyRecord | lam => rfl
  | pair a b ha hb | record _ a b ha hb =>
    obtain ⟨a',b'⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ha a',hb b'⟩
  | variant _ a ha => exact ha h
  | _ => contradiction

theorem pureValue_purifies (t : Resolved s) (h : pureValue t = true) (S : List SemanticSignature)
    (Γ : List (Binding s)) : C690.LetComposition.CanPurify S Γ t.embed := by
  induction t with
  | lit b =>
    intro out t
    cases t with
    | lit bounds => exact .lit ⟨bounds.1,Common.rowEmpty_le _⟩
  | emptyRecord =>
    intro out t
    cases t with
    | emptyRecord bounds => exact .emptyRecord ⟨bounds.1,Common.rowEmpty_le _⟩
  | lam b => exact C690.LetComposition.lambda_purifies _ _ _
  | variant tag a ih =>
    intro out t
    cases t with
    | variant ta above => exact .variant (ih h _ ta) ⟨above.1,Common.rowEmpty_le _⟩
  | pair a b ha hb =>
    obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp h
    intro out t
    cases t with
    | pair ta tb above =>
      exact .pair (ha pa _ ta) (hb pb _ tb) ⟨above.1,fun _ ev => ev.elim False.elim False.elim⟩
  | record tag a b ha hb =>
    obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp h
    intro out t
    cases t with
    | record ta tb width above =>
      exact .record (ha pa _ ta) (hb pb _ tb) width ⟨above.1,fun _ ev => ev.elim False.elim False.elim⟩
  | _ => contradiction

variable {table : List (Decl n)} {Γ : Decoder n s E}

def provedPureLet {a b : Resolved s} (h : pureValue a = true)
    (p : Packet table E Γ a.embed) (q : Packet table E (polyΓ Γ a.embed) b.embed) :
    Packet table E Γ (.letE a.embed b.embed) :=
  ⟨PureParam p q,polyCheck p q,fun v e w => q.read v e w.2,
   fun v e out =>
     (C691.ValueLet.pureable_value_has_only_one_semantic_branch _ _ _ _ (pureValue_has_value_shape a h)
       (pureValue_purifies a h _ _) out).trans (poly_model p q v e out)⟩

end Yulang.I144.C693.GenericFamily
