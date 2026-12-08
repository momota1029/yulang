import Goal.FunctionOrder
import Goal.Intro

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LiteralLet

mutual
  /-- A binding is transported by a rule for its variable reads, not by an
  equality of semantic types. Captured value contexts are transported too. -/
  inductive BindingMap (enums : List EnumDecl) : Binding → Binding → Prop where
    | direct {source target} :
      (∀ {p : Polarity} {ty : Ty Empty p} {scope : List Binding} {i : Nat},
        scope[i]? = some target → BindingTyping enums source ty →
        LocalTyping enums scope (.var i) ty) →
      BindingMap enums source target
    | capture {rhs old new} : ContextMap enums old new →
      BindingMap enums (.poly rhs old) (.poly rhs new)

  inductive ContextMap (enums : List EnumDecl) : List Binding → List Binding → Prop where
    | nil : ContextMap enums [] []
    | cons {old new source target} : BindingMap enums source target → ContextMap enums old new →
      ContextMap enums (source::old) (target::new)
end

theorem sameBinding (enums : List EnumDecl) (b : Binding) : BindingMap enums b b :=
  .direct (fun found typing => .var found typing)

theorem mapPrefix {enums : List EnumDecl} {old new : List Binding}
    (front : List Binding) (mapped : ContextMap enums old new) :
    ContextMap enums (front++old) (front++new) := by
  induction front with
  | nil => exact mapped
  | cons b bs ih => exact .cons (sameBinding _ b) ih

theorem sameContext (enums : List EnumDecl) (ctx : List Binding) : ContextMap enums ctx ctx :=
by simpa only [List.append_nil] using mapPrefix ctx (ContextMap.nil (enums := enums))

theorem mappedIndex {enums : List EnumDecl} {old new : List Binding}
    (mapped : ContextMap enums old new) (i : Nat) (source : Binding)
    (atOld : old[i]? = some source) :
    ∃ target, new[i]? = some target ∧ BindingMap enums source target := by
  induction i generalizing old new with
  | zero =>
    cases mapped with
    | nil => simp at atOld
    | cons first tail =>
      simp at atOld
      subst source
      exact ⟨_,rfl,first⟩
  | succ i ih =>
    cases mapped with
    | nil => simp at atOld
    | cons first tail => exact ih tail atOld

/-- Results are transported for any context map, including a lambda or
pattern front and a value let that captured a previous binding. -/
theorem transport {enums : List EnumDecl} {old new : List Binding}
    {p : Polarity} {ty : Ty Empty p} {expr : Expr}
    (typing : LocalTyping enums old expr ty) (mapped : ContextMap enums old new) :
    LocalTyping enums new expr ty := by
  revert new
  change ∀ dst : List Binding, ContextMap enums old dst → LocalTyping enums dst expr ty
  apply LocalTyping.rec
    (motive_1 := fun scope term {_} type _ => ∀ (dst : List Binding), ContextMap enums scope dst →
      LocalTyping enums dst term type)
    (motive_2 := fun bind {_} type _ => ∀ {other scope i}, BindingMap enums bind other →
      scope[i]? = some other → LocalTyping enums scope (.var i) type)
    (motive_3 := fun scope fields ty _ => ∀ (dst : List Binding), ContextMap enums scope dst →
      FieldsTyping enums dst fields ty)
    (motive_4 := fun scope input arms out _ => ∀ (dst : List Binding), ContextMap enums scope dst →
      ArmsTyping enums dst input arms out) (t := typing)
  case var =>
    intro polarity scope i b type lookup binding ih dst mapped
    obtain ⟨other,found,rel⟩ := mappedIndex mapped i _ lookup
    exact ih rel found
  case lit => intro scope v dst _; exact LocalTyping.lit
  case lam =>
    intro scope input output e _ ih dst mapped
    exact LocalTyping.lam (ih _ (.cons (sameBinding _ _) mapped))
  case app =>
    intro scope ef ea d r _ _ f a dst mapped
    exact LocalTyping.app (f _ mapped) (a _ mapped)
  case letValue =>
    intro polarity scope rhs type body out val _ _ r b dst mapped
    exact LocalTyping.letValue val (r _ mapped) (b _ (.cons (.capture mapped) mapped))
  case letMono =>
    intro polarity scope rhs input body out _ _ r b dst mapped
    exact LocalTyping.letMono (r _ mapped) (b _ (.cons (sameBinding _ _) mapped))
  case record =>
    intro scope fs row _ ih dst mapped
    exact LocalTyping.record (ih _ mapped)
  case field =>
    intro polarity scope e label type _ ih dst mapped
    exact LocalTyping.field (ih _ mapped)
  case ctor =>
    intro scope f t decl args ok found dst _
    exact LocalTyping.ctor ok found
  case caseE =>
    intro scope e input arms out _ nonempty exhaustive _ eIH armsIH dst mapped
    exact LocalTyping.caseE (eIH _ mapped) nonempty exhaustive (armsIH _ mapped)
  case subsume =>
    intro scope e t u _ le ih dst mapped
    exact LocalTyping.subsume (ih _ mapped) le
  case check =>
    intro scope e t d _ ok ih dst mapped
    exact LocalTyping.check (ih _ mapped) ok
  case mono =>
    intro type b scope i rel atI
    cases rel with
    | direct f => exact f atI BindingTyping.mono
  case parameter =>
    intro polarity input type seen b scope i rel atI
    cases rel with
    | direct f => exact f atI (BindingTyping.parameter seen)
  case signature =>
    intro s ty inst b scope i rel atI
    cases rel with
    | direct f => exact f atI (BindingTyping.signature inst)
  case poly =>
    intro polarity captured rhs type actual ih b scope i rel atI
    cases rel with
    | direct f => exact f atI (BindingTyping.poly actual)
    | capture mapped => exact LocalTyping.var atI (BindingTyping.poly (ih _ mapped))
  case nil => intro; intros; exact FieldsTyping.nil
  case cons =>
    intro scope e t fs tail label _ _ eIH fsIH dst mapped
    exact FieldsTyping.cons (eIH _ mapped) (fsIH _ mapped)
  case nil => intro; intros; exact ArmsTyping.nil
  case cons =>
    intro scope input pattern vars body out arms matched _ _ bodyIH armsIH dst mapped
    exact ArmsTyping.cons matched (bodyIH _ (mapPrefix _ mapped)) (armsIH _ mapped)


/-- A ground value can be put in the input-signature environment without
adding a parameter, choosing a generalization policy, or sharing disjoint
instantiation slots. -/
def signature : Literal → Signature
  | .int _ => ⟨0,.int⟩
  | .bool _ => ⟨0,.bool⟩
  | .unit => ⟨0,.unit⟩

def prim (v : Literal) : MonoTy := Intro.literalBody v

theorem signature_exact (l : Literal) (t : MonoTy) :
    (signature l).Instance t ↔ t = prim l := by
  constructor
  · rintro ⟨a,_,_,rfl⟩
    cases l <;> rfl
  · rintro rfl
    cases l <;> exact ⟨fun _ i => i.elim0,fun i => i.elim0,
      (fun b h => False.elim ((List.not_mem_nil : b ∉ []) h)),rfl⟩

def Origin (e : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer, t =>
    match e with | .lit v => Subtype (prim v) t | _ => True
  | .demand, d =>
    match e with | .lit v => Accepts CastTable.empty (prim v) d | _ => True

theorem readLiteral {enums : List EnumDecl} {scope : List Binding} {e : Expr}
    {p : Polarity} {ty : Ty Empty p} (typed : LocalTyping enums scope e ty) : Origin e ty := by
  apply LocalTyping.rec (motive_1 := fun _ e {_} t _ => Origin e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case lit => intro ctx value; cases value <;> exact Order.subtype_refl _
  case subsume =>
    intro ctx e t u _ compared ih
    cases e <;> try exact True.intro
    exact Order.subtype_trans ih compared
  case check =>
    intro ctx e t d _ fits ih
    cases e <;> try exact True.intro
    exact ih CastTable.empty d fits

theorem literalTyped (enums : List EnumDecl) (scope : List Binding) (v : Literal) :
    LocalTyping enums scope (.lit v) (prim v) := by
  cases v <;> exact LocalTyping.lit

private theorem sigTyped (enums : List EnumDecl) {scope : List Binding} {i : Nat} (v : Literal)
    (found : scope[i]? = some (.signature (signature v))) :
    LocalTyping enums scope (.var i) (prim v) :=
  LocalTyping.var found (BindingTyping.signature ((signature_exact v _).mpr rfl))

private theorem mono_to_sig (enums : List EnumDecl) (v : Literal) (t : MonoTy)
    (below : Subtype (prim v) t) : BindingMap enums (.mono t) (.signature (signature v)) := by
  apply BindingMap.direct
  intro p ty scope i found old
  cases old
  exact LocalTyping.subsume (sigTyped enums v found) below

private theorem poly_to_sig (enums : List EnumDecl) (v : Literal) (scope : List Binding) :
    BindingMap enums (.poly (.lit v) scope) (.signature (signature v)) := by
  apply BindingMap.direct
  intro mode t dest i found old
  cases old with
  | poly typed =>
    cases mode with
    | producer => exact LocalTyping.subsume (sigTyped enums v found) (readLiteral typed)
    | demand => exact LocalTyping.check (sigTyped enums v found) (readLiteral typed)

private theorem sig_to_poly (enums : List EnumDecl) (v : Literal) (scope : List Binding) :
    BindingMap enums (.signature (signature v)) (.poly (.lit v) scope) := by
  apply BindingMap.direct
  intro mode t dst i found old
  cases old with
  | signature inst =>
    have eq := (signature_exact v _).mp inst
    rw [eq]
    exact LocalTyping.var found (BindingTyping.poly (literalTyped _ _ _))

private def Readback (enums : List EnumDecl) (scope : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | _, t =>
    match e with
    | .letE (.lit v) body => LocalTyping enums (.signature (signature v) :: scope) body t
    | _ => True

theorem letForward {enums : List EnumDecl} {scope : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums scope e t) : Readback enums scope e t := by
  apply LocalTyping.rec (motive_1 := fun ctx e {_} ty _ => Readback enums ctx e ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro mode scope rhs t body out _ _ typed _ _
    cases rhs <;> try exact True.intro
    exact transport typed (.cons (poly_to_sig _ _ _) (sameContext _ _))
  case letMono =>
    intro mode scope rhs t body out origin typed _ _
    cases rhs <;> try exact True.intro
    exact transport typed (.cons (mono_to_sig _ _ _ (readLiteral origin)) (sameContext _ _))
  case subsume =>
    intro scope e t u _ compared ih
    cases e with
    | letE rhs body =>
      cases rhs with
      | lit v => exact LocalTyping.subsume ih compared
      | _ => exact True.intro
    | _ => exact True.intro
  case check =>
    intro scope e t d _ fits ih
    cases e with
    | letE rhs body =>
      cases rhs with
      | lit v => exact LocalTyping.check ih fits
      | _ => exact True.intro
    | _ => exact True.intro

theorem letBackward {enums : List EnumDecl} {scope : List Binding} {v : Literal} {body : Expr}
    {p : Polarity} {t : Ty Empty p}
    (inner : LocalTyping enums (.signature (signature v)::scope) body t) :
    LocalTyping enums scope (.letE (.lit v) body) t :=
  LocalTyping.letValue rfl (literalTyped enums scope v)
    (transport inner (.cons (sig_to_poly enums v scope) (sameContext enums scope)))

def extend (env : Env) (value : Literal) : Env := ⟨signature value::env.locals,env.enums⟩

theorem typing_iff (env : Env) (v : Literal) (body : Expr) (t : MonoTy) :
    Typing env (.letE (.lit v) body) t ↔ Typing (extend env v) body t :=
  ⟨fun h => letForward h,letBackward⟩


end Yulang.Goal.LiteralLet
