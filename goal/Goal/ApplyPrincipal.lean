import Goal.IntroPrincipal
import Goal.LexicalCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ApplyPrincipal

private def AtCallBoundary : Expr → Prop
  | .var _ | .lit _ | .lam _ | .app _ _ | .ctor _ _ | .record _ => True
  | .field source _ => AtCallBoundary source
  | .letE (.lit _) body => AtCallBoundary body
  | _ => False

private def RootBinding : Binding → Prop
  | .parameter _ => False
  | .poly (.lit _) _ => True
  | .poly _ _ => False
  | _ => True

private def RootScope (scope : List Binding) : Prop :=
  ∀ (i : Nat) (b : Binding), scope[i]? = some b → RootBinding b

private theorem rootCons {ctx : List Binding} {b : Binding} (safe : RootScope ctx)
    (allowed : RootBinding b) : RootScope (b::ctx) := by
  intro i target got
  cases i with
  | zero =>
    simp at got
    subst target
    exact allowed
  | succ j => exact safe j target got

private def NegativeAtRoot (enums : List EnumDecl) (scope : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, _ => True
  | .demand, demand =>
    RootScope scope → AtCallBoundary expr →
      ∃ base : MonoTy, LocalTyping enums scope expr base ∧ Accepts CastTable.empty base demand

/-- At the root and inside literal let scopes a negative check still factors
through a producer; lambda parameters are deliberately not admitted here. -/
private theorem negativeAtScope {enums : List EnumDecl} {ctx : List Binding} {expr : Expr}
    {p : Polarity} {type : Ty Empty p} (typed : LocalTyping enums ctx expr type) :
    NegativeAtRoot enums ctx expr type := by
  apply LocalTyping.rec
    (motive_1 := fun scope term {_} ty _ => NegativeAtRoot enums scope term ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode scope i binding type lookup result _
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root _
      have allow := root i binding lookup
      cases result with
      | parameter promised => exact False.elim allow
      | poly h =>
        rename_i unused captured rhs
        cases rhs with
        | lit v =>
          exact ⟨LiteralLet.prim v,LocalTyping.var lookup
            (BindingTyping.poly (LiteralLet.literalTyped _ _ _)),LiteralLet.readLiteral h⟩
        | _ => exact False.elim allow
  case letValue =>
    intro mode scope rhs type body output isVal rhsTyped bodyTyped _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root allowed
      cases rhs with
      | lit value =>
        obtain ⟨base,found,fits⟩ := ih (rootCons root True.intro) allowed
        exact ⟨base,LocalTyping.letValue isVal rhsTyped found,fits⟩
      | _ => exact False.elim allowed
  case letMono =>
    intro mode scope rhs type body output rhsTyped bodyTyped _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root allowed
      cases rhs with
      | lit value =>
        obtain ⟨base,found,fits⟩ := ih (rootCons root True.intro) allowed
        exact ⟨base,LocalTyping.letMono rhsTyped found,fits⟩
      | _ => exact False.elim allowed
  case field =>
    intro mode scope source label type _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro atRoot allowed
      obtain ⟨base,produced,fits⟩ := ih atRoot allowed
      obtain ⟨field,below,accepts⟩ := Records.reveal_demanded_field base label type fits
      exact ⟨field,LocalTyping.field (LocalTyping.subsume produced below),accepts⟩
  case check =>
    intro scope expr source demand actual fit _ _ _
    exact ⟨source,actual,fit⟩

private theorem negativeAtRoot (env : Env) {ctx : List Binding} {expr : Expr}
    {demand : Demand} (typed : LocalTyping env.enums ctx expr demand)
    (root : ctx = env.locals.map Binding.signature) (allowed : AtCallBoundary expr) :
    ∃ base : MonoTy, LocalTyping env.enums ctx expr base ∧ Accepts CastTable.empty base demand := by
  apply negativeAtScope typed ?_ allowed
  intro i b found
  rw [root,List.getElem?_map] at found
  cases h : env.locals[i]? with
  | none => simp [h] at found
  | some sig =>
    simp [h] at found
    subst b
    exact True.intro

private def ExposedCall (enums : List EnumDecl) (scope : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, output =>
    match expr with
    | .app fn arg =>
      ∃ d : Demand, ∃ result : MonoTy,
        LocalTyping enums scope fn (.arrow (p := .producer) d result) ∧
          LocalTyping enums scope arg d ∧ Subtype result output
    | _ => True
  | .demand, _ => True

private theorem exposedCall {enums : List EnumDecl} {scope : List Binding} {expr : Expr}
    {p : Polarity} {type : Ty Empty p} (typed : LocalTyping enums scope expr type) :
    ExposedCall enums scope expr type := by
  apply LocalTyping.rec
    (motive_1 := fun ctx term {_} ty _ => ExposedCall enums ctx term ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case app =>
    intro scope fn arg d out f a _ _
    exact ⟨d,out,f,a,Order.subtype_refl _⟩
  case subsume =>
    intro scope expr src dst _ sub old
    cases expr <;> try exact True.intro
    obtain ⟨d, out, f, a, low⟩ := old
    exact ⟨d,out,f,a,Order.subtype_trans low sub⟩

private theorem formOfEmit {n : Nat} (expr : Expr) (ctx : List (Intro.Slot n))
    (next : Nat) (type : Ty (Fin n) .producer)
    (ok : Intro.emit ctx next expr = some type) : IntroPrincipal.IntroForm expr := by
  revert ctx next type
  apply Expr.rec
    (motive_1 := fun e => ∀ ctx next ty, Intro.emit ctx next e = some ty → IntroPrincipal.IntroForm e)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  all_goals try (intro; intros ctx next ty hit; simp [Intro.emit] at hit)
  case lam =>
    intro body ih ctx next ty ok
    by_cases h : next < n
    · cases read : Intro.emit (Intro.Slot.bound ⟨next,h⟩ :: ctx) (next+1) body with
      | none => simp [Intro.emit,h,read] at ok
      | some result => exact ih _ _ _ read
    · simp [Intro.emit,h] at ok
  all_goals intros; simp [Intro.emit] at *

private theorem fitIntroOfHit (env : Env) (expr : Expr) (scheme : Scheme)
    (ok : Impl.inferIntro env expr = .ok scheme) : IntroPrincipal.IntroForm expr := by
  unfold Impl.inferIntro Intro.compile at ok
  dsimp only at ok
  cases hit : Intro.emit
      (n := Intro.signatureCapacity env.locals + Intro.binderCount expr)
      (env.locals.map Intro.Slot.signature) (Intro.signatureCapacity env.locals) expr with
  | none => simp [hit] at ok
  | some result => exact formOfEmit expr _ _ _ hit

private theorem callBoundary (env : Env) (expr : Expr) (scheme : Scheme)
    (ok : Impl.inferFast env expr = .ok scheme) : AtCallBoundary expr := by
  cases expr <;> try exact True.intro
  all_goals simp [Impl.inferFast, Impl.inferIntro, Intro.compile, Intro.emit] at ok

private theorem outputOfArrow {fn : Scheme} {d : Ty (Fin fn.parameters) .demand}
    {out : Ty (Fin fn.parameters) .producer} (shape : fn.body = .arrow d out)
    {base : MonoTy} (actual : fn.Instance base) : ∃ domain result, base = .arrow domain result := by
  obtain ⟨a,_,_,h⟩ := actual
  rw [shape] at h
  exact ⟨d.subst a,out.subst a,h.symm⟩

private theorem returnsPacket (fn arg result : Scheme) (ok : Apply.solve fn arg = some result) :
    ∃ input output, fn.body = .arrow input output ∧ result = Apply.packet fn arg input output := by
  unfold Apply.solve at ok
  split at ok
  · rename_i input output arrowEq
    dsimp only at ok
    split at ok
    · exact ⟨input,output,arrowEq,(Option.some.inj ok).symm⟩
    · contradiction
  · contradiction

private theorem applyPacketCoverage (env : Env) (ef ea : Expr) (f a : Scheme)
    (sin : Ty (Fin f.parameters) .demand) (sout : Ty (Fin f.parameters) .producer)
    (arrowEq : f.body = .arrow sin sout) (allowed : AtCallBoundary ea)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, (Apply.packet f a sin sout).Instance inst ∧ Subtype inst t := by
  obtain ⟨d, r, fTyped, aChecked, low⟩ := exposedCall typed
  obtain ⟨arg, aTyped, fits⟩ := negativeAtRoot env aChecked rfl allowed
  obtain ⟨fBase, fModel, fSub⟩ := fCover (.arrow d r) fTyped
  obtain ⟨aBase, aModel, aSub⟩ := aCover arg aTyped
  obtain ⟨domain, codomain, rfl⟩ := outputOfArrow arrowEq fModel
  have accepts : Accepts CastTable.empty aBase domain :=
    FunctionOrder.sub_arrow_accepts_argument fSub (aSub CastTable.empty d fits)
  have lower : Subtype codomain t := Order.subtype_trans
    (FunctionOrder.sub_arrow_result fSub) low
  exact ⟨codomain, Apply.combine_instances f a sin sout arrowEq domain codomain aBase
    fModel aModel accepts, lower⟩

private theorem applyCoverage (env : Env) (ef ea : Expr) (f a packet : Scheme)
    (pHit : Apply.solve f a = some packet) (allowed : AtCallBoundary ea)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, packet.Instance inst ∧ Subtype inst t := by
  obtain ⟨sin,sout,arrowEq,rfl⟩ := returnsPacket f a packet pHit
  exact applyPacketCoverage env ef ea f a sin sout arrowEq allowed fCover aCover t typed

private theorem recoveredCoverage (env : Env) (ef ea : Expr) (f a packet : Scheme)
    (pHit : Impl.recoveredApplication f a = some packet) (allowed : AtCallBoundary ea)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, packet.Instance inst ∧ Subtype inst t := by
  unfold Impl.recoveredApplication at pHit
  cases fast : Apply.solve f a with
  | some first =>
    simp [fast] at pHit
    subst packet
    exact applyCoverage env ef ea f a first fast allowed fCover aCover t typed
  | none =>
    cases guided : Impl.guidedApplication f a with
    | some result =>
      simp [fast,guided] at pHit
      subst packet
      obtain ⟨sin,sout,shape,rfl,_⟩ := Impl.guided_shape _ _ _ guided
      exact applyPacketCoverage env ef ea f a sin sout shape allowed fCover aCover t typed
    | none =>
      by_cases ok : LexicalWitness.hasWitness (BoundedCall.packet f a) = true
      · simp [fast,guided,ok] at pHit
        subst packet
        obtain ⟨d,r,headTyped,argChecked,lower⟩ := exposedCall typed
        obtain ⟨arg,argTyped,fits⟩ := negativeAtRoot env argChecked rfl allowed
        obtain ⟨head,headModel,callView⟩ := fCover _ headTyped
        obtain ⟨arg',argModel,argBelow⟩ := aCover _ argTyped
        exact ⟨r,BoundedCall.pack f a head arg' d r headModel argModel callView
          (argBelow CastTable.empty d fits),lower⟩
      · simp [fast,guided,ok] at pHit

private theorem reuseIntro (env : Env) (e : Expr) (scheme : Scheme)
    (form : IntroPrincipal.IntroForm e) (real : Impl.inferFast env e = .ok scheme)
    (t : MonoTy) (typed : Typing env e t) :
    ∃ inst, scheme.Instance inst ∧ Subtype inst t := by
  obtain ⟨s, inst, hit, h, low⟩ := IntroPrincipal.inferFast_principal_on_intro env e t form typed
  rw [real] at hit
  cases hit
  exact ⟨inst,h,low⟩

/-- Whenever the current executable inference succeeds, the one actual
returned scheme is principal for every type of that source expression.
This still needs a separate proof that inference succeeds on every typable
expression; the success premise is not part of the frozen theorem. -/
theorem returnedFast_is_principal (env : Env) (expr : Expr) :
    ∀ result, Impl.inferFast env expr = .ok result →
      ∀ type, Typing env expr type →
        ∃ inst, result.Instance inst ∧ Subtype inst type := by
  apply Expr.rec (motive_1 := fun e => ∀ result, Impl.inferFast env e = .ok result →
    ∀ type, Typing env e type → ∃ inst, result.Instance inst ∧ Subtype inst type)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i s actual t typed
    exact reuseIntro env (.var i) s True.intro actual t typed
  case lit =>
    intro v s actual t typed
    exact reuseIntro env (.lit v) s True.intro actual t typed
  case lam =>
    intro body _ s actual t typed
    exact reuseIntro env _ s (fitIntroOfHit env _ s actual) actual t typed
  case ctor =>
    intro family tag scheme actual out typed
    cases found : MonomorphicCtor.emit env family tag with
    | none => simp [Impl.inferFast,Impl.inferCtor,found] at actual
    | some result =>
      simp [Impl.inferFast,Impl.inferCtor,found] at actual
      subst scheme
      exact MonomorphicCtor.emitted_principal env family tag result found out typed
  case app =>
    intro ef ea fnSmall argSmall s actual t typed
    cases fHit : Impl.inferFast env ef with
    | error err => simp [Impl.inferFast, Impl.applyInferred, fHit] at actual
    | ok f =>
      cases aHit : Impl.inferFast env ea with
      | error err => simp [Impl.inferFast, Impl.applyInferred, fHit, aHit] at actual
      | ok a =>
        cases pHit : Apply.solve f a with
        | none => simp [Impl.inferFast, Impl.applyInferred, fHit, aHit, pHit] at actual
        | some packet =>
          simp [Impl.inferFast, Impl.applyInferred, fHit, aHit, pHit] at actual
          subst s
          exact applyCoverage env ef ea f a packet pHit (callBoundary env ea a aHit)
            (fnSmall f fHit) (argSmall a aHit) t typed
  all_goals intros; simp [Impl.inferFast, Impl.inferIntro, Intro.compile, Intro.emit] at *

/-- The actual return of the fixed entry covers every declarative type of
that expression, whether it came from fast application or lexical generation. -/
theorem returnedBase_is_principal (env : Env) (expr : Expr) (scheme : Scheme)
    (actual : Impl.inferBase env expr = .ok scheme)
    (target : MonoTy) (typed : Typing env expr target) :
    ∃ inst, scheme.Instance inst ∧ Subtype inst target := by
  unfold Impl.inferBase at actual
  cases fast : Impl.inferFast env expr with
  | ok result =>
    simp [fast] at actual
    subst scheme
    exact returnedFast_is_principal env expr result fast target typed
  | error why =>
    cases lex : LexicalWitness.run env expr with
    | none => simp [fast,lex] at actual
    | some result =>
      simp [fast,lex] at actual
      subst scheme
      exact LexicalCoverage.lexical_witness_covers env expr result target lex typed


private def RecordLower (env : Env) (ctx : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, out =>
    match expr with
    | .record fields =>
      ∃ row, FieldsTyping env.enums ctx fields row ∧ Subtype (.record row) out
    | .field source label =>
      ∃ field : MonoTy, LocalTyping env.enums ctx source
        (Ty.record (p := .producer) (.cons label field .nil)) ∧ Subtype field out
    | _ => True
  | .demand, _ => True

private theorem recordLower (env : Env) {ctx : List Binding} {e : Expr}
    {p : Polarity} {ty : Ty Empty p} (actual : LocalTyping env.enums ctx e ty) :
    RecordLower env ctx e ty := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} ty _ => RecordLower env scope e ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := actual)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case record =>
    intro scope fields type actual _
    exact ⟨type,actual,Order.subtype_refl _⟩
  case field =>
    intro p scope source label type actual _
    cases p with
    | demand => exact True.intro
    | producer => exact ⟨type,actual,Order.subtype_refl _⟩
  case subsume =>
    intro scope expr before after original step ih
    cases expr <;> try exact True.intro
    · obtain ⟨row,model,smaller⟩ := ih
      exact ⟨row,model,Order.subtype_trans smaller step⟩
    · obtain ⟨field,model,smaller⟩ := ih
      exact ⟨field,model,Order.subtype_trans smaller step⟩

private def Covered (env : Env) (e : Expr) : Prop :=
  ∀ s, Impl.infer env e = .ok s →
    ∀ t, Typing env e t → ∃ actual, s.Instance actual ∧ Subtype actual t

private def CoveredFields (env : Env) (fields : List (Nat × Expr)) : Prop :=
  ∀ p, Impl.inferFields env fields = .ok p →
    ∀ target, FieldsTyping env.enums (env.locals.map Binding.signature) fields target →
      ∃ actual, p.scheme.Instance (.record actual) ∧ RecordOrder.Pairs actual target

private theorem ordinaryCovered (env : Env) (e : Expr) (ordinary : Impl.extensionBoundary e = false) :
    Covered env e := by
  intro scheme actual t typed
  rw [Impl.outsideExtension_eq env e ordinary] at actual
  exact returnedBase_is_principal env e scheme actual t typed

private theorem extendCovered (env : Env) (label : Nat) (e : Expr) (tail : List (Nat × Expr))
    (headCoverage : Covered env e) (tailCoverage : CoveredFields env tail) :
    CoveredFields env ((label,e)::tail) := by
  intro out actual target declarative
  cases known : Impl.infer env e with
  | error why => simp [Impl.inferFields,Impl.addField,known] at actual
  | ok head =>
    cases tailKnown : Impl.inferFields env tail with
    | error why => simp [Impl.inferFields,Impl.addField,known,tailKnown] at actual
    | ok rest =>
      simp [Impl.inferFields,Impl.addField,known,tailKnown] at actual
      subst out
      cases declarative with
      | cons headTyped tailTyped =>
        obtain ⟨h,hm,below⟩ := headCoverage head known _ headTyped
        obtain ⟨t,tm,pairs⟩ := tailCoverage rest tailKnown _ tailTyped
        exact ⟨.cons label h t, Records.extend_pack label head rest h t hm tm,
          RecordOrder.consCovariant label below pairs⟩

private theorem actualBoundary (env : Env) (expr : Expr) :
    ∀ scheme, Impl.infer env expr = .ok scheme → AtCallBoundary expr := by
  revert env
  apply Expr.rec (motive_1 := fun e =>
    ∀ env scheme, Impl.infer env e = .ok scheme → AtCallBoundary e)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case field =>
    intro inner label ih env scheme actual
    rw [Impl.infer_field_eq] at actual
    cases source : Impl.infer env inner with
    | error why => simp [source,Impl.select] at actual
    | ok ready => exact ih env ready source
  case letE =>
    intro rhs body _ bodyIH env scheme actual
    cases rhs with
    | lit value =>
      rw [Impl.infer_literal_let] at actual
      exact bodyIH (LiteralLet.extend env value) scheme actual
    | _ =>
      rw [Impl.outsideExtension_eq _ _ rfl] at actual
      simp [Impl.inferBase,Impl.inferFast,Impl.inferIntro,Intro.compile,Intro.emit,
        LexicalWitness.run,Lexical.generate,Lexical.deferredRoot,Lexical.emit] at actual
  case caseE =>
    intro source arms _ _ env scheme actual
    rw [Impl.outsideExtension_eq _ _ rfl] at actual
    simp [Impl.inferBase,Impl.inferFast,Impl.inferIntro,Intro.compile,Intro.emit,
      LexicalWitness.run,Lexical.generate,Lexical.deferredRoot,Lexical.emit] at actual

/-- The actual result covers every declarative producer type, including
recursive record literals and first-visible-field selections. -/
theorem returned_is_principal (env : Env) (expr : Expr) : Covered env expr := by
  revert env
  apply Expr.rec (motive_1 := fun e => ∀ env, Covered env e)
    (motive_2 := fun fields => ∀ env, CoveredFields env fields)
    (motive_3 := fun _ => True) (motive_4 := fun arg => ∀ env, Covered env arg.2)
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case var => intro i env; exact ordinaryCovered env (.var i) rfl
  case lit => intro v env; exact ordinaryCovered env (.lit v) rfl
  case lam => intro body _ env; exact ordinaryCovered env (.lam body) rfl
  case letE =>
    intro rhs body _ bodyIH env
    cases rhs with
    | lit value =>
      intro out got target typed
      rw [Impl.infer_literal_let] at got
      exact bodyIH (LiteralLet.extend env value) out got target
        ((LiteralLet.typing_iff env value body target).mp typed)
    | _ => exact ordinaryCovered env _ rfl
  case ctor => intro f t env; exact ordinaryCovered env (.ctor f t) rfl
  case caseE => intro source arms _ _ env; exact ordinaryCovered env (.caseE source arms) rfl
  case record =>
    intro fields allFields env out got target typed
    cases fast : Impl.inferBase env (.record fields) with
    | ok prior =>
      simp [Impl.infer.eq_1,fast] at got
      subst out
      exact returnedBase_is_principal env _ prior fast target typed
    | error why =>
      cases constructed : Impl.inferFields env fields with
      | error e => simp [Impl.infer.eq_1,fast,Impl.wrapFields,constructed] at got
      | ok result =>
        simp [Impl.infer.eq_1,fast,Impl.wrapFields,constructed] at got
        subst out
        obtain ⟨declared,fieldTyping,resultBelow⟩ := recordLower env typed
        obtain ⟨row,model,pairs⟩ := allFields env result constructed declared fieldTyping
        exact ⟨.record row,model,Order.subtype_trans (RecordOrder.covariant pairs) resultBelow⟩
  case field =>
    intro e label ih env out got target typed
    rw [Impl.infer.eq_1] at got
    cases previous : Impl.inferBase env (.field e label) with
    | ok prior =>
      simp [previous] at got
      subst out
      exact returnedBase_is_principal env _ prior previous target typed
    | error why =>
      cases record : Impl.infer env e with
      | error e => simp [previous,record,Impl.select] at got
      | ok packet =>
        cases selected : Records.project packet label with
        | none =>
          by_cases valid : LexicalWitness.hasWitness (Records.bounded packet label) = true
          · simp [previous,record,Impl.select,selected,valid] at got
            subst out
            obtain ⟨field,sourceTyped,below⟩ := recordLower env typed
            obtain ⟨raw,inst,bound⟩ := ih env packet record _ sourceTyped
            exact ⟨field,Records.bounded_pack packet label raw field inst bound,below⟩
          · simp [previous,record,Impl.select,selected,valid] at got
        | some result =>
          simp [previous,record,Impl.select,selected] at got
          subst out
          obtain ⟨field,sourceTyped,below⟩ := recordLower env typed
          obtain ⟨visible,inst,less⟩ := Records.project_covers packet result label field selected
            (ih env packet record _ sourceTyped)
          exact ⟨visible,inst,Order.subtype_trans less below⟩
  case app =>
    intro fn arg fIH aIH env scheme actual t typed
    cases base : Impl.inferBase env (.app fn arg) with
    | ok result =>
      rw [Impl.keepBase env _ result base] at actual
      cases actual
      exact returnedBase_is_principal env _ _ base t typed
    | error why =>
      rw [Impl.infer_app_after_base_error _ _ _ why base] at actual
      cases fHit : Impl.infer env fn with
      | error e => simp [Impl.applyRecovered,fHit] at actual
      | ok fs =>
        cases aHit : Impl.infer env arg with
        | error e => simp [Impl.applyRecovered,fHit,aHit] at actual
        | ok ascheme =>
          cases solved : Impl.recoveredApplication fs ascheme with
          | none => simp [Impl.applyRecovered,fHit,aHit,solved] at actual
          | some result =>
            simp [Impl.applyRecovered,fHit,aHit,solved] at actual
            subst scheme
            exact recoveredCoverage env fn arg fs ascheme result solved
              (actualBoundary env arg ascheme aHit) (fIH env fs fHit) (aIH env ascheme aHit) t typed
  case nil =>
    intro env packet got target typed
    simp [Impl.inferFields] at got
    subst packet
    cases typed
    exact ⟨.nil,Records.empty_has_model,fun label need selected => by
      simp [CastExtension.fieldAt] at selected⟩
  case cons =>
    intro pair tail one many env
    rcases pair with ⟨label,e⟩
    exact extendCovered env label e tail (one env) (many env)
  case mk => intro l e one; exact one

/-- Completion of the frozen main now reduces to completeness of the current
entry. This is an implication for that same entry, not a replacement target. -/
theorem principal_if_complete (h : Complete Impl.infer) : Principal Impl.infer := by
  intro env expr type typed
  obtain ⟨out, actual⟩ := h env expr type typed
  obtain ⟨inst, hInst, lower⟩ := returned_is_principal env expr out actual type typed
  exact ⟨out,inst,actual,hInst,lower⟩

end Yulang.Goal.ApplyPrincipal
