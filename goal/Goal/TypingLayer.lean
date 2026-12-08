import Goal.AliasVariables
import Goal.ClosedCase

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.TypingLayer

private def excluded : Expr → Prop
  | .ctor _ _ => True
  | _ => False

/-- Raw outer rules for the lexical fragment. Their children are original
declarative judgments; only conversions at the current root are factored out. -/
inductive Raw (enums : List EnumDecl) (ctx : List Binding) :
    Expr → {p : Polarity} → Ty Empty p → Prop where
  | variable {p i b} {t : Ty Empty p} : ctx[i]? = some b → BindingTyping enums b t → Raw enums ctx (.var i) t
  | literal (v : Literal) : Raw enums ctx (.lit v) (LiteralLet.prim v)
  | lambda {body d u} : LocalTyping enums (.parameter d::ctx) body u →
      Raw enums ctx (.lam body) (.arrow (p := .producer) d u)
  | applyE {f a d u} : LocalTyping enums ctx f (.arrow (p := .producer) d u) →
      LocalTyping enums ctx a d → Raw enums ctx (.app f a) u
  | valueLet {p r b} {u : MonoTy} {t : Ty Empty p} : r.isValue = true →
      LocalTyping enums ctx r u → LocalTyping enums (.poly r ctx::ctx) b t →
      Raw enums ctx (.letE r b) t
  | monoLet {p r b u} {t : Ty Empty p} :
      LocalTyping enums ctx r u → LocalTyping enums (.mono u::ctx) b t →
      Raw enums ctx (.letE r b) t
  | recordE {fields row} : FieldsTyping enums ctx fields row →
      Raw enums ctx (.record fields) (.record row)
  | fieldE {p e label} {u : Ty Empty p} : LocalTyping enums ctx e (.record (.cons label u .nil)) →
      Raw enums ctx (.field e label) u
  | caseDirect {s input arms out} : LocalTyping enums ctx s input → arms ≠ [] →
      ClosedCase.CoveredHeader enums input arms → ArmsTyping enums ctx input arms out →
      Raw enums ctx (.caseE s arms) out
  | other {e p} {t : Ty Empty p} : excluded e → LocalTyping enums ctx e t → Raw enums ctx e t

/-- Any rewrite preserving the unconverted root typing rules preserves
subsumption and the demand check automatically. -/
theorem map {enums : List EnumDecl} {src : List Binding} {e : Expr} {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums src e t)
    (dst : List Binding) (target : Expr)
    (onRaw : ∀ {q : Polarity} {u : Ty Empty q}, Raw enums src e u → LocalTyping enums dst target u) :
    LocalTyping enums dst target t := by
  revert dst target
  apply LocalTyping.rec
    (motive_1 := fun ctx e {_} u _ => ∀ (dst : List Binding) (target : Expr),
      (∀ {q : Polarity} {r : Ty Empty q}, Raw enums ctx e r → LocalTyping enums dst target r) →
      LocalTyping enums dst target u)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p ctx i b t seen h _ dst target f; exact f (.variable seen h)
  case lit =>
    intro ctx v dst target f
    cases v <;> exact f (.literal _)
  case lam => intro ctx d u e h _ dst target f; exact f (.lambda h)
  case app => intro ctx e a d u f arg _ _ dst target R; exact R (.applyE f arg)
  case letValue => intro p ctx r u b t val hR hB _ _ dst target f; exact f (.valueLet val hR hB)
  case letMono => intro p ctx r u b t hR hB _ _ dst target f; exact f (.monoLet hR hB)
  case record => intro ctx fs row t _ dst target f; exact f (.recordE t)
  case field => intro p ctx e label t h _ dst target f; exact f (.fieldE h)
  case ctor => intro ctx family tag decl args found selected dst target f
               exact f (.other True.intro (LocalTyping.ctor found selected))
  case caseE =>
    intro ctx e input arms out hs nonempty exhaustive ha _ _ dst target f
    apply f (.caseDirect hs nonempty ?_ ha)
    rcases exhaustive with ⟨⟨pat,b⟩,mem,seen⟩ | ⟨family,decl,eq,found,each⟩
    · exact Or.inl ⟨(pat,b),mem,by cases pat <;> exact seen⟩
    · refine Or.inr ⟨family,decl,eq,found,?_⟩
      intro t valid
      obtain ⟨⟨pat,b⟩,mem,seen⟩ := each t valid
      exact ⟨(pat,b),mem,by cases pat <;> exact seen⟩
  case subsume => intro ctx e u v _ below ih dst target f; exact LocalTyping.subsume (ih dst target f) below
  case check => intro ctx e u d _ fits ih dst target f; exact LocalTyping.check (ih dst target f) fits

private def CtorContext (enums : List EnumDecl) (e : Expr) {p : Polarity} (t : Ty Empty p) : Prop :=
  match e with
  | .ctor family tag => ∀ ctx, LocalTyping enums ctx (.ctor family tag) t
  | _ => True

theorem ctor_context {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (d : LocalTyping enums ctx e t) : CtorContext enums e t := by
  apply LocalTyping.rec (motive_1 := fun _ e {_} t _ => CtorContext enums e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := d)
  all_goals try (intros; exact True.intro)
  case ctor => intro _ _ _ _ _ decl payload new; exact LocalTyping.ctor decl payload
  case subsume =>
    intro _ e _ _ _ below ih
    cases e <;> try exact True.intro
    intro new
    exact LocalTyping.subsume (ih new) below
  case check =>
    intro _ e _ _ _ held ih
    cases e <;> try exact True.intro
    intro new
    exact LocalTyping.check (ih new) held

end Yulang.Goal.TypingLayer
