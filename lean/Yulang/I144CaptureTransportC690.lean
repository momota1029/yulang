import Yulang.I144LocalExactnessC690

/-! General transport of independent typing under refinement of bindings,
including the stored captures of a generalized let. A stronger
monomorphic computation may replace a weaker one. A polymorphic
binding keeps the same source body and refines just the saved context.
No family valuation, row support, or inferred scheme is assumed. -/
namespace Yulang.I144.C690.CaptureTransport
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

mutual
inductive Bind (S : List SemanticSignature) : Binding s → Binding s → Prop
  | same (a : Binding s) : Bind S a a
  | mono {a b : Computation} : Comp.le Common.model b a → Bind S (.mono a) (.mono b)
  | poly {v : Expr s} {xs ys : List (Binding s)} : Env S xs ys → Bind S (.poly v xs) (.poly v ys)

  | generalize {v : Expr s} {Γ : List (Binding s)} {a : Common.Ty} :
      Typing S Γ v (Comp.pure Common.model a) →
      Bind S (.mono (Comp.pure Common.model a)) (.poly v Γ)

inductive Env (S : List SemanticSignature) : List (Binding s) → List (Binding s) → Prop
  | nil (ys : List (Binding s)) : Env S [] ys
  | cons : Bind S a b → Env S xs ys → Env S (a::xs) (b::ys)
end

variable {S : List SemanticSignature} {xs ys : List (Binding s)}

theorem Env.same (xs : List (Binding s)) : Env S xs xs := by
  induction xs with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (.same a) ih

theorem Env.head (h : Env S xs ys) (a : Binding s) : Env S (a :: xs) (a :: ys) :=
  .cons (.same a) h

theorem Env.lookup (h : Env S xs ys) (k : Nat) (a : Binding s)
    (found : xs[k]? = some a) : ∃ b, ys[k]? = some b ∧ Bind S a b := by
  induction xs generalizing ys k a with
  | nil => simp at found
  | cons src xs ih =>
    cases h with
    | @cons _ dst _ tail binding env =>
      cases k with
      | zero =>
        have eq : src = a := Option.some.inj found
        subst a
        exact ⟨dst,rfl,binding⟩
      | succ k =>
        obtain ⟨b,hit,f⟩ := ih env k a found
        exact ⟨b,hit,f⟩

theorem typing_refines {S : List SemanticSignature} {Γ Δ : List (Binding s)} {term : Expr s}
    {out : Computation} (source : Typing S Γ term out) (ρ : Env S Γ Δ) : Typing S Δ term out := by
  induction source using Typing.rec
    (motive_2 := fun b c _ => ∀ replacement, Bind S b replacement → BindingTyping S replacement c)
    generalizing Δ
  case var hit _ ih =>
    obtain ⟨b,hw,bind⟩ := ρ.lookup _ _ hit
    exact .var hw (ih b bind)
  case lit h => exact .lit h
  case lam _ out ih => exact .lam (ih (ρ.head _)) out
  case app _ _ out f a => exact .app (f ρ) (a ρ) out
  case letValue v _ _ a b => exact .letValue v (a ρ) (b (.cons (.poly ρ) ρ))
  case letComputed _ _ out a b => exact .letComputed (a ρ) (b (ρ.head _)) out
  case branch _ _ _ out c a b => exact .branch (c ρ) (a ρ) (b ρ) out
  case pair _ _ out a b => exact .pair (a ρ) (b ρ) out
  case fst _ out a => exact .fst (a ρ) out
  case snd _ out a => exact .snd (a ρ) out
  case emptyRecord h => exact .emptyRecord h
  case record _ _ width out a b => exact .record (a ρ) (b ρ) width out
  case recordDefault _ _ width out a b => exact .recordDefault (a ρ) (b ρ) width out
  case field _ out a => exact .field (a ρ) out
  case variant _ out a => exact .variant (a ρ) out
  case request hit _ value row payload => exact .request hit (payload ρ) value row
  case boundary _ value row inner => exact .boundary (inner ρ) value row
  case handler hit allow _ _ _ vt rt action ret arms =>
    exact .handler hit allow (action ρ) (ret (ρ.head _))
      (fun locals => arms locals ((ρ.head _).head _)) vt rt
  case multiHandler hit allow _ _ _ vt rt outcome action ret arms =>
    exact .multiHandler hit allow (action ρ) (ret (ρ.head _))
      (fun k locals => arms k locals ((ρ.head _).head _)) vt rt outcome
  case partialHandler hit allow _ _ _ vt rt outcome action ret arms =>
    exact .partialHandler hit allow (action ρ) (ret (ρ.head _))
      (fun k locals => arms k locals ((ρ.head _).head _)) vt rt outcome
  case mono le _ p =>
    cases p with
    | same => exact .mono le
    | mono x => exact .mono (FamilySemantics.le_trans _ _ _ x le)
    | generalize v =>
      exact .poly (Yulang.I143.C687.Subsumption.typing v ⟨le.1,Common.rowEmpty_le _⟩)
        (Common.rowEmpty_le _)
  case poly _ row ih _ p =>
    cases p with
    | same => exact .poly (ih (Env.same _)) row
    | poly r => exact .poly (ih r) row
  case signature h _ p =>
    cases p
    exact .signature h

theorem closed_weakening {S : List SemanticSignature} {term : Expr s} {out : Computation}
    (closed : Typing S [] term out) (Γ : List (Binding s)) : Typing S Γ term out :=
  typing_refines closed (.nil Γ)

end Yulang.I144.C690.CaptureTransport
