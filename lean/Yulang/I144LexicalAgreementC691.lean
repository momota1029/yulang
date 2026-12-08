import Yulang.I144OuterBoundaryC691

/-! Declaration transport depends only on operation references and saved
lexical environments. It mirrors the independent Typing rules, not
the solver. The public resolved syntax does not contain multi/partial
handlers; their abstract core constructors are excluded explicitly. -/
namespace Yulang.I144.C691.Lexical
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)

def Agree (S T : List SemanticSignature) : Expr s → Prop
  | .var _ | .lit _ | .emptyRecord => True
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a => Agree S T a
  | .app a b | .letE a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    Agree S T a ∧ Agree S T b
  | .branch c a b => Agree S T c ∧ Agree S T a ∧ Agree S T b
  | .request k a => S[k]? = T[k]? ∧ Agree S T a
  | .handler _ k a r op => S[k]? = T[k]? ∧ Agree S T a ∧ Agree S T r ∧ Agree S T op
  | .multiHandler .. | .partialHandler .. => False

mutual
inductive Stable (S T : List SemanticSignature) : Binding s → Prop where
  | mono (out : Computation) : Stable S T (.mono out)
  | signature {n : Nat} (f : (Fin n → Common.Ty) → Computation) : Stable S T (.signature n f)
  | poly {e : Expr s} {Γ : List (Binding s)} : Agree S T e → Context S T Γ → Stable S T (.poly e Γ)

inductive Context (S T : List SemanticSignature) : List (Binding s) → Prop where
  | nil : Context S T []
  | cons : Stable S T a → Context S T as → Context S T (a::as)
end

variable {S T : List SemanticSignature}

theorem lookup {Γ : List (Binding s)} (good : Context S T Γ) (k : Nat) (b : Binding s)
    (found : Γ[k]? = some b) : Stable S T b := by
  induction Γ generalizing k with
  | nil => simp at found
  | cons x xs ih =>
    cases good with
    | cons first rest =>
      cases k with
      | zero => exact (Option.some.inj found) ▸ first
      | succ n => exact ih rest n found

theorem retype {Γ : List (Binding s)} {e : Expr s} {out : Computation}
    (derivation : Typing S Γ e out) (same : Agree S T e) (good : Context S T Γ) :
    Typing T Γ e out := by
  induction derivation using Typing.rec
    (motive_2 := fun b c _ => Stable S T b → BindingTyping T b c)
  case var found binding ih => exact .var found (ih (lookup good _ _ found))
  case lit h => exact .lit h
  case lam _ out ih => exact .lam (ih same (.cons (.mono _) good)) out
  case app _ _ out f a => exact .app (f same.1 good) (a same.2 good) out
  case letValue value _ _ v b => exact .letValue value (v same.1 good) (b same.2 (.cons (.poly same.1 good) good))
  case letComputed _ _ out v b => exact .letComputed (v same.1 good) (b same.2 (.cons (.mono _) good)) out
  case branch _ _ _ out c a b => exact .branch (c same.1 good) (a same.2.1 good) (b same.2.2 good) out
  case pair _ _ out a b => exact .pair (a same.1 good) (b same.2 good) out
  case fst _ out ih => exact .fst (ih same good) out
  case snd _ out ih => exact .snd (ih same good) out
  case emptyRecord out => exact .emptyRecord out
  case record _ _ width out a b => exact .record (a same.1 good) (b same.2 good) width out
  case recordDefault _ _ width out a b => exact .recordDefault (a same.1 good) (b same.2 good) width out
  case field _ out ih => exact .field (ih same good) out
  case variant _ out ih => exact .variant (ih same good) out
  case request hit _ ty row ih => exact .request (same.1.symm.trans hit) (ih same.2 good) ty row
  case boundary _ ty row ih => exact .boundary (ih same good) ty row
  case handler hit allow _ _ _ ty row act ret arm =>
    exact .handler (same.1.symm.trans hit) allow (act same.2.1 good)
      (ret same.2.2.1 (.cons (.mono _) good))
      (fun locals => arm locals same.2.2.2 (.cons (.mono _) (.cons (.mono _) good))) ty row
  case multiHandler => exact False.elim same
  case partialHandler => exact False.elim same
  case mono sub _ => exact .mono sub
  case signature sub _ => exact .signature sub
  case poly _ row ih stable =>
    cases stable with
    | poly body saved => exact .poly (ih body saved) row

end Yulang.I144.C691.Lexical
