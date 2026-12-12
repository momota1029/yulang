import Goal.ClosedBounds
import Goal.SharedMonoCoverage
import Goal.IntroPrincipal
import Goal.LexicalCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ApplyPrincipal

mutual
  private inductive RootBinding : Binding → Prop where
    | mono (t : MonoTy) : RootBinding (.mono t)
    | signature (s : Signature) : RootBinding (.signature s)
    | capture {rhs : Expr} {ctx : List Binding} :
      rhs.isValue = true → RootScope ctx → RootBinding (.poly rhs ctx)

  private inductive RootScope : List Binding → Prop where
    | nil : RootScope []
    | cons {b : Binding} {ctx : List Binding} : RootBinding b → RootScope ctx → RootScope (b::ctx)
end

private theorem rootIndex {ctx : List Binding} (i : Nat) (b : Binding)
    (root : RootScope ctx) (found : ctx[i]? = some b) : RootBinding b := by
  induction i generalizing ctx with
  | zero =>
    cases root with
    | nil => simp at found
    | cons first rest =>
      simp at found
      subst b
      exact first
  | succ i ih =>
    cases root with
    | nil => simp at found
    | cons first rest => exact ih rest found

private theorem signaturesRoot (sigs : List Signature) : RootScope (sigs.map Binding.signature) := by
  induction sigs with
  | nil => exact .nil
  | cons s rest ih => exact .cons (.signature s) ih

private def NegativeAtRoot (enums : List EnumDecl) (scope : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, _ => True
  | .demand, demand =>
    RootScope scope →
      ∃ base : MonoTy, LocalTyping enums scope expr base ∧ Accepts CastTable.empty base demand

private def NegativeBinding (enums : List EnumDecl) (b : Binding) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, _ => True
  | .demand, need =>
    RootBinding b → ∃ t : MonoTy, BindingTyping enums b t ∧ Accepts CastTable.empty t need

/-- A pure demand on the actual composition boundary factors through a
producer and an empty-table check. A value let inherits this property from
the captured source's original root scope, not from a guessed annotation. -/
private theorem negativeAtScope {enums : List EnumDecl} {ctx : List Binding} {expr : Expr}
    {p : Polarity} {type : Ty Empty p} (typed : LocalTyping enums ctx expr type) :
    NegativeAtRoot enums ctx expr type := by
  apply LocalTyping.rec
    (motive_1 := fun scope term {_} ty _ => NegativeAtRoot enums scope term ty)
    (motive_2 := fun b {_} ty _ => NegativeBinding enums b ty)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode scope i binding type lookup result ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root
      obtain ⟨t,inst,fits⟩ := ih (rootIndex i binding root lookup)
      exact ⟨t,LocalTyping.var lookup inst,fits⟩
  case letValue =>
    intro mode scope rhs type body output val rhsTyped bodyTyped _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root
      obtain ⟨base,found,fits⟩ := ih (.cons (.capture val root) root)
      exact ⟨base,LocalTyping.letValue val rhsTyped found,fits⟩
  case letMono =>
    intro mode scope rhs type body output rhsTyped bodyTyped _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root
      obtain ⟨base,found,fits⟩ := ih (.cons (.mono type) root)
      exact ⟨base,LocalTyping.letMono rhsTyped found,fits⟩
  case field =>
    intro mode scope source label type _ ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro atRoot
      obtain ⟨base,produced,fits⟩ := ih atRoot
      obtain ⟨field,below,accepts⟩ := Records.reveal_demanded_field base label type fits
      exact ⟨field,LocalTyping.field (LocalTyping.subsume produced below),accepts⟩
  case check =>
    intro scope expr source demand actual fit _ _
    exact ⟨source,actual,fit⟩
  case parameter =>
    intro mode d t guarantee
    cases mode with
    | producer => exact True.intro
    | demand => intro excluded; cases excluded
  case poly =>
    intro mode captured rhs t proof ih
    cases mode with
    | producer => exact True.intro
    | demand =>
      intro root
      cases root with
      | capture value saved =>
        obtain ⟨base,typed,fits⟩ := ih saved
        exact ⟨base,BindingTyping.poly typed,fits⟩

private theorem negativeAtRoot (env : Env) {ctx : List Binding} {expr : Expr}
    {demand : Demand} (typed : LocalTyping env.enums ctx expr demand)
    (root : ctx = env.locals.map Binding.signature) :
    ∃ base : MonoTy, LocalTyping env.enums ctx expr base ∧ Accepts CastTable.empty base demand := by
  exact negativeAtScope typed (root.symm ▸ signaturesRoot env.locals)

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
    (arrowEq : f.body = .arrow sin sout)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, (Apply.packet f a sin sout).Instance inst ∧ Subtype inst t := by
  obtain ⟨d, r, fTyped, aChecked, low⟩ := exposedCall typed
  obtain ⟨arg, aTyped, fits⟩ := negativeAtRoot env aChecked rfl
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
    (pHit : Apply.solve f a = some packet)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, packet.Instance inst ∧ Subtype inst t := by
  obtain ⟨sin,sout,arrowEq,rfl⟩ := returnsPacket f a packet pHit
  exact applyPacketCoverage env ef ea f a sin sout arrowEq fCover aCover t typed

private theorem recoveredCoverage (env : Env) (ef ea : Expr) (f a packet : Scheme)
    (pHit : Impl.recoveredApplication f a = some packet)
    (fCover : ∀ t, Typing env ef t → ∃ inst, f.Instance inst ∧ Subtype inst t)
    (aCover : ∀ t, Typing env ea t → ∃ inst, a.Instance inst ∧ Subtype inst t)
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ inst, packet.Instance inst ∧ Subtype inst t := by
  unfold Impl.recoveredApplication at pHit
  cases fast : Apply.solve f a with
  | some first =>
    simp [fast] at pHit
    subst packet
    exact applyCoverage env ef ea f a first fast fCover aCover t typed
  | none =>
    cases guided : Impl.guidedApplication f a with
    | some result =>
      simp [fast,guided] at pHit
      subst packet
      obtain ⟨sin,sout,shape,rfl,_⟩ := Impl.guided_shape _ _ _ guided
      exact applyPacketCoverage env ef ea f a sin sout shape fCover aCover t typed
    | none =>
      by_cases ok : LexicalWitness.hasWitness (BoundedCall.packet f a) = true
      · simp [fast,guided,ok] at pHit
        subst packet
        obtain ⟨d,r,headTyped,argChecked,lower⟩ := exposedCall typed
        obtain ⟨arg,argTyped,fits⟩ := negativeAtRoot env argChecked rfl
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
          exact applyCoverage env ef ea f a packet pHit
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
    cases lex : AliasRoutes.lexical env expr with
    | none => simp [fast,lex] at actual
    | some result =>
      simp [fast,lex] at actual
      subst scheme
      exact AliasRoutes.lexical_covers env expr result target lex typed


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

theorem root_demand_factors (env : Env) (term : Expr) (d : Demand)
    (typed : LocalTyping env.enums (env.locals.map Binding.signature) term d) :
    ∃ t : MonoTy, Typing env term t ∧ Accepts CastTable.empty t d :=
  negativeAtRoot env typed rfl

theorem application_children_typed (env : Env) (f x : Expr) (type : MonoTy)
    (typed : Typing env (.app f x) type) :
    ∃ fn arg : MonoTy, Typing env f fn ∧ Typing env x arg := by
  obtain ⟨d,out,hasFn,required,_⟩ := exposedCall typed
  obtain ⟨value,hasArg,_⟩ := negativeAtRoot env required rfl
  exact ⟨.arrow d out,value,hasFn,hasArg⟩

theorem field_source_typed (env : Env) (source : Expr) (label : Nat) (type : MonoTy)
    (typed : Typing env (.field source label) type) :
    ∃ field, Typing env source (.record (.cons label field .nil)) ∧ Subtype field type :=
  recordLower env typed

theorem record_fields_typed (env : Env) (fields : List (Nat × Expr)) (type : MonoTy)
    (typed : Typing env (.record fields) type) :
    ∃ row, FieldsTyping env.enums (env.locals.map Binding.signature) fields row :=
  let ⟨row,each,_⟩ := recordLower env typed
  ⟨row,each⟩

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

private theorem enumArmsCoverage (env : Env) (family : Nat) (arms : List (Pattern × Expr))
    (covered : ∀ arm ∈ arms, ∀ localEnv, Covered localEnv arm.2)
    (out : Scheme) (returned : Impl.inferEnumArms env family arms = .ok out) :
    ClosedCase.CoveredArms env family arms out := by
  induction arms generalizing out with
  | nil =>
    simp [Impl.inferEnumArms] at returned
    subst out
    exact ClosedCase.empty_covers env family
  | cons arm tail ih =>
    rcases arm with ⟨pat,body⟩
    rw [Impl.inferEnumArms] at returned
    cases planned : ClosedCase.plan env family pat with
    | none => simp [planned] at returned
    | some codes =>
      cases firstBuilt : Impl.infer (ClosedCase.extend env codes) body with
      | error failure => simp [planned,firstBuilt] at returned
      | ok head =>
        cases following : Impl.inferEnumArms env family tail with
        | error failure => simp [planned,firstBuilt,following] at returned
        | ok rest =>
          simp [planned,firstBuilt,following] at returned
          subst out
          exact ClosedCase.join_covers env family pat body codes planned tail head rest
            (covered (pat,body) List.mem_cons_self (ClosedCase.extend env codes) head firstBuilt)
            (ih (fun arm used => covered arm (List.mem_cons_of_mem _ used)) rest following)

private theorem enumSymbolicCoverage (env : Env) (src : Expr) (arms : List (Pattern × Expr))
    (source : Scheme) (srcCover : ∀ t, Typing env src t → ∃ u, source.Instance u ∧ Subtype u t)
    (covered : ∀ arm ∈ arms, ∀ localEnv, Covered localEnv arm.2)
    (scheme : Scheme) (returned : Impl.enumSymbolic env arms source
      (fun family => Impl.inferEnumArms env family arms) = .ok scheme)
    (target : MonoTy) (typed : Typing env (.caseE src arms) target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  obtain ⟨family,cases,ready,built,attached⟩ := Impl.enumSymbolic_shape _ _ _ _ _ returned
  obtain ⟨rfl,_⟩ := ClosedCase.tryAttach_shape _ _ _ _ attached
  obtain ⟨input,armOut,typedSrc,typedArms,less⟩ := SingleCase.case_view env src arms target typed
  have same := ClosedCase.input_family family ready typedArms
  subst input
  obtain ⟨u,inSrc,asNominal⟩ := srcCover _ typedSrc
  obtain ⟨t,armInst,lower⟩ := enumArmsCoverage env family arms covered cases built armOut typedArms
  have yes : Accepts CastTable.empty (.nominal family) (.nominal family) := by
    intro k q needed
    cases k <;> cases q <;> exact needed
  exact ⟨t,ClosedCase.attach_pack family cases source t u armInst inSrc
    (asNominal CastTable.empty _ yes),Order.subtype_trans lower less⟩

private theorem enumRouteCoverage (env : Env) (src : Expr) (arms : List (Pattern × Expr))
    (sourceCovered : Covered env src)
    (covered : ∀ arm ∈ arms, ∀ localEnv, Covered localEnv arm.2)
    (scheme : Scheme) (returned : Impl.enumRoute env arms (Impl.infer env src)
      (fun family => Impl.inferEnumArms env family arms) = .ok scheme)
    (target : MonoTy) (typed : Typing env (.caseE src arms) target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  unfold Impl.enumRoute at returned
  cases source : Impl.infer env src with
  | error failure => simp [source] at returned
  | ok ready =>
    by_cases defaults : DefaultCase.nonemptyWildcards arms = true
    · have ran : Impl.inferEnumArms env 0 arms = .ok scheme := by
        simpa [source,defaults] using returned
      obtain ⟨input,preferred,_,branches,lower⟩ := SingleCase.case_view env src arms target typed
      have nominal : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal 0) arms preferred :=
        DefaultCase.retarget_wildcards (DefaultCase.nonemptyWildcards_all defaults) branches
      obtain ⟨t,member,below⟩ := enumArmsCoverage env 0 arms covered scheme ran preferred nominal
      exact ⟨t,member,Order.subtype_trans below lower⟩
    ·
      cases shape : ready.body with
      | nominal family =>
        by_cases yes : ClosedCase.header env family arms = true
        · simp [source,defaults,shape,yes] at returned
          obtain ⟨actual,preferred,_,armsTyped,less⟩ := SingleCase.case_view env src arms target typed
          have eq := ClosedCase.input_family family yes armsTyped
          subst actual
          obtain ⟨t,inst,below⟩ := enumArmsCoverage env family arms covered scheme returned preferred armsTyped
          exact ⟨t,inst,Order.subtype_trans below less⟩
        · simp [source,defaults,shape,yes] at returned
      | _ =>
        simp [source,defaults,shape] at returned
        exact enumSymbolicCoverage env src arms ready (sourceCovered ready source)
          covered scheme returned target typed

/-- The actual result covers every declarative producer type, including
recursive record literals and first-visible-field selections. -/
theorem returned_is_principal (env : Env) (expr : Expr) : Covered env expr := by
  revert env
  apply Expr.rec (motive_1 := fun e => ∀ env, Covered env e)
    (motive_2 := fun fields => ∀ env, CoveredFields env fields)
    (motive_3 := fun arms => ∀ arm ∈ arms, ∀ env, Covered env arm.2) (motive_4 := fun arg => ∀ env, Covered env arg.2)
    (motive_5 := fun arm => ∀ env, Covered env arm.2) (t := expr)
  all_goals try (intros; exact True.intro)
  case var => intro i env; exact ordinaryCovered env (.var i) rfl
  case lit => intro v env; exact ordinaryCovered env (.lit v) rfl
  case lam => intro body _ env; exact ordinaryCovered env (.lam body) rfl
  case letE =>
    intro rhs body rhsIH bodyIH env
    by_cases computed : rhs.isValue = false
    · intro out got target typed
      rw [Impl.infer_computed_let _ _ _ computed] at got
      cases src : Impl.infer env rhs with
      | error why => simp [src] at got
      | ok scheme =>
        cases read : ComputedLet.read scheme.body with
        | none =>
          cases ready : AliasRoutes.shared env scheme body with
          | none => simp [src,read,Impl.finishShared,ready] at got
          | some picked =>
            simp [src,read,Impl.finishShared,ready] at got
            subst out
            obtain ⟨t,typedRhs,typedBody⟩ := ComputedLet.exposeMono typed computed
            obtain ⟨u,inst,below⟩ := rhsIH env scheme src t typedRhs
            exact AliasRoutes.shared_covers env scheme body picked ready u target inst
              (SharedMonoCoverage.lower_scope env body u t target below typedBody)
        | some tag =>
          simp [src,read] at got
          obtain ⟨t,typedRhs,typedBody⟩ := ComputedLet.exposeMono typed computed
          obtain ⟨u,inst,below⟩ := rhsIH env scheme src t typedRhs
          rw [ComputedLet.scheme_result read inst] at below
          exact bodyIH (ComputedLet.extend env tag) out got target (ComputedLet.closeScope typedBody below)
    · have value : rhs.isValue = true := by cases h : rhs.isValue <;> simp_all
      intro out got target typed
      rw [Impl.infer_value_let _ _ _ value] at got
      cases src : Impl.infer env rhs with
      | error why => simp [src] at got
      | ok scheme =>
        cases read : BoundlessLet.fromScheme scheme with
        | none =>
          cases checked : AliasRoutes.bounded env scheme body with
          | none => simp [src,read,Impl.finishBoundedValue,checked] at got
          | some chosen =>
            simp [src,read,Impl.finishBoundedValue,checked] at got
            subst out
            have bodyTyped := BoundlessLet.body_in_value_scope env rhs body target typed
            have negative (need : Demand) (source : LocalTyping env.enums
                (env.locals.map Binding.signature) rhs need) :
                ∃ u, scheme.Instance u ∧ Accepts CastTable.empty u need := by
              obtain ⟨t,context,fits⟩ := negativeAtRoot env source rfl
              obtain ⟨u,inst,small⟩ := rhsIH env scheme src t context
              exact ⟨u,inst,small CastTable.empty need fits⟩
            exact AliasRoutes.bounded_covers env rhs body scheme chosen checked
              (rhsIH env scheme src) negative
              (let proof := Impl.implemented_returns_are_sound env rhs scheme src
               let ⟨t,inst⟩ := proof.1
               ⟨t,proof.2 t inst⟩) target bodyTyped
        | some sig =>
          simp [src,read] at got
          have cover (t : MonoTy) (actual : Typing env rhs t) :
              ∃ u, sig.Instance u ∧ Subtype u t := by
            obtain ⟨u,inst,low⟩ := rhsIH env scheme src t actual
            exact ⟨u,(BoundlessLet.same_instances scheme sig read u).mpr inst,low⟩
          have lowered := BoundlessLet.rebind_covers env rhs body sig target cover
            (fun _ h => negativeAtRoot env h rfl) typed
          exact bodyIH (BoundlessLet.extend env sig) out got target lowered
  case ctor => intro f t env; exact ordinaryCovered env (.ctor f t) rfl
  case caseE =>
    intro src arms srcIH armsIH env scheme got target typed
    cases arms with
    | nil =>
      rw [Impl.infer_enum_case _ _ _ rfl rfl] at got
      exact enumRouteCoverage env src [] (srcIH env) armsIH scheme got target typed
    | cons arm rest =>
      rcases arm with ⟨pat,body⟩
      cases rest with
      | cons next tail =>
        rcases next with ⟨nextPat,nextBody⟩
        cases base : Impl.inferBase env (.caseE src ((pat,body)::(nextPat,nextBody)::tail)) with
        | ok landed =>
          rw [Impl.infer.eq_1,base] at got
          cases got
          exact returnedBase_is_principal env _ _ base target typed
        | error why =>
          have whyEq : why = .untypable := by
            cases why <;> first | rfl | simp [Impl.inferBase,Impl.inferFast] at base
          subst why
          cases pat <;> (rw [Impl.infer_enum_case _ _ _ rfl base] at got
                         exact enumRouteCoverage env src _ (srcIH env) armsIH scheme got target typed)
      | nil =>
        cases pat with
        | ctor family tag arity =>
          rw [Impl.infer_enum_case _ _ _ rfl rfl] at got
          exact enumRouteCoverage env src _ (srcIH env) armsIH scheme got target typed
        | wildcard =>
          rw [Impl.infer_wildcard_case] at got
          cases entered : Impl.infer env src with
          | error why => simp [entered] at got
          | ok lhs =>
            simp [entered] at got
            obtain ⟨_,_,lower⟩ := SingleCase.wildcard_covers env src body target typed
            exact armsIH (.wildcard,body) List.mem_cons_self env scheme got target lower
        | bind =>
          rw [Impl.infer_bind_case] at got
          cases entered : Impl.infer env src with
          | error why => simp [entered] at got
          | ok lhs =>
            cases key : ComputedLet.read lhs.body with
            | none =>
              cases ready : AliasRoutes.shared env lhs body with
              | none => simp [entered,key,Impl.finishShared,ready] at got
              | some picked =>
                simp [entered,key,Impl.finishShared,ready] at got
                subst scheme
                obtain ⟨t,typedSrc,typedBody⟩ := SingleCase.bind_covers env src body target typed
                obtain ⟨u,inside,below⟩ := srcIH env lhs entered t typedSrc
                exact AliasRoutes.shared_covers env lhs body picked ready u target inside
                  (SharedMonoCoverage.lower_scope env body u t target below typedBody)
            | some tag =>
              simp [entered,key] at got
              obtain ⟨t,typedSrc,typedBody⟩ := SingleCase.bind_covers env src body target typed
              obtain ⟨u,inside,below⟩ := srcIH env lhs entered t typedSrc
              rw [ComputedLet.scheme_result key inside] at below
              exact armsIH (.bind,body) List.mem_cons_self (ComputedLet.extend env tag) scheme got target
                (ComputedLet.closeScope typedBody below)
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
              (fIH env fs fHit) (aIH env ascheme aHit) t typed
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
  case nil => simp
  case cons =>
    intro arm rest head tail current mem env
    rcases List.mem_cons.mp mem with rfl | later
    · exact head env
    · exact tail current later env
  case mk => intro pat body one; exact one

/-- Completion of the frozen main now reduces to completeness of the current
entry. This is an implication for that same entry, not a replacement target. -/
theorem principal_if_complete (h : Complete Impl.infer) : Principal Impl.infer := by
  intro env expr type typed
  obtain ⟨out, actual⟩ := h env expr type typed
  obtain ⟨inst, hInst, lower⟩ := returned_is_principal env expr out actual type typed
  exact ⟨out,inst,actual,hInst,lower⟩


/-- Construction needs no model search after the children have returned.
Every written field, including a later duplicate label, has its own
typing premise in the unchanged declarative judgment. -/
theorem complete_record (env : Env) (fields : List (Nat × Expr)) (t : MonoTy)
    (typed : Typing env (.record fields) t)
    (children : ∀ entry ∈ fields, ∀ u, Typing env entry.2 u →
      ∃ s, Impl.infer env entry.2 = .ok s) :
    ∃ s, Impl.infer env (.record fields) = .ok s := by
  have each (fs : List (Nat × Expr)) (row : RecordTy Empty .producer)
      (parts : FieldsTyping env.enums (env.locals.map Binding.signature) fs row) :
      ∀ entry ∈ fs, ∃ u, Typing env entry.2 u := by
    induction fs generalizing row with
    | nil => simp
    | cons entry tail ih =>
      rcases entry with ⟨label,term⟩
      cases parts with
      | cons head rest =>
        intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨_,head⟩
        · exact ih _ rest q later
  obtain ⟨row,parts⟩ := record_fields_typed env fields t typed
  apply (Impl.infer_record_accepts_iff env fields).mpr
  intro entry member
  obtain ⟨u,derivable⟩ := each fields row parts entry member
  exact children entry member u derivable

/-- If the actual receiver scheme is principal, a declarative projection
provides a finite model of the exact projection constraints. The fresh
output slot is not assumed to be inhabited before using that derivation. -/
theorem projection_packet_has_model (env : Env) (source : Expr) (label : Nat) (s : Scheme)
    (receiver : Impl.infer env source = .ok s) (t : MonoTy)
    (typed : Typing env (.field source label) t) :
    ∃ u, (Records.bounded s label).Instance u ∧ Subtype u t := by
  obtain ⟨u,asRecord,lower⟩ := field_source_typed env source label t typed
  obtain ⟨value,fromSource,bound⟩ :=
    returned_is_principal env source s receiver (.record (.cons label u .nil)) asRecord
  exact ⟨u,Records.bounded_pack s label value u fromSource bound,lower⟩

/-- The field step as used by the public entry: after receiver completeness,
only support of its actual bounded packet is needed. No witness or solver
success is an input to this induction step. -/
theorem complete_normalized_field (env : Env) (source : Expr) (label : Nat) (s : Scheme)
    (receiver : Impl.infer env source = .ok s)
    (supported : GraphNormalize.supported (Records.bounded s label) = true)
    (t : MonoTy) (typed : Typing env (.field source label) t) :
    ∃ out, Impl.infer env (.field source label) = .ok out := by
  obtain ⟨u,inst,_⟩ := projection_packet_has_model env source label s receiver t typed
  let packet := Records.bounded s label
  have ready := GraphNormalize.positive_complete packet supported ⟨u,inst⟩
  have witness : LexicalWitness.hasWitness packet = true := by
    cases early : LexicalWitness.exactGraph packet with
    | none => exact LexicalWitness.decided_normalized _ true early ready
    | some v =>
      cases v
      · exact False.elim (LexicalWitness.exact_graph_negative packet early ⟨u,inst⟩)
      · exact LexicalWitness.decided_original _ true early
  rw [Impl.infer_field_eq,receiver]
  cases direct : Records.project s label with
  | none => exact ⟨packet,by simp [Impl.select,direct,witness,packet]⟩
  | some p => exact ⟨p,by simp [Impl.select,direct]⟩

/-- A genuine completeness step at the application entry: when both
children returned, the function packet has an arrow head and the combined
packet is closed with supported closed bounds, a declarative application
cannot be rejected by its witness search. Open packets are not covered. -/
theorem complete_closed_application (env : Env) (ef ea : Expr) (fn arg : Scheme)
    (readFn : Impl.infer env ef = .ok fn) (readArg : Impl.infer env ea = .ok arg)
    (input : Ty (Fin fn.parameters) .demand) (output : Ty (Fin fn.parameters) .producer)
    (isArrow : fn.body = .arrow input output)
    (closed : (Apply.packet fn arg input output).parameters = 0)
    (fragment : ClosedBounds.SupportedAt (Apply.packet fn arg input output)
      (LexicalWitness.proposal (Apply.packet fn arg input output)))
    (t : MonoTy) (typed : Typing env (.app ef ea) t) :
    ∃ scheme, Impl.infer env (.app ef ea) = .ok scheme := by
  obtain ⟨requested,result,typedF,checkedA,_⟩ := exposedCall typed
  obtain ⟨source,typedA,sourceFits⟩ := negativeAtRoot env checkedA rfl
  obtain ⟨left,fnInst,fnBelow⟩ :=
    returned_is_principal env ef fn readFn (.arrow requested result) typedF
  obtain ⟨right,argInst,argBelow⟩ := returned_is_principal env ea arg readArg source typedA
  obtain ⟨d,out,rfl⟩ := outputOfArrow isArrow fnInst
  have fits := FunctionOrder.sub_arrow_accepts_argument fnBelow
    (argBelow CastTable.empty requested sourceFits)
  have inhab : (Apply.packet fn arg input output).Instance out :=
    Apply.combine_instances fn arg input output isArrow d out right fnInst argInst fits
  have witness := (ClosedBounds.closed_scheme_exact _ closed fragment).mpr ⟨out,inhab⟩
  have fastEnough : Impl.guidedApplication fn arg = some (Apply.packet fn arg input output) := by
    unfold Impl.guidedApplication
    rw [isArrow]
    simp [witness]
  cases baseline : Impl.inferBase env (.app ef ea) with
  | ok chosen => exact ⟨chosen,Impl.keepBase env _ _ baseline⟩
  | error why =>
    rw [Impl.infer_app_after_base_error _ _ _ _ baseline,readFn,readArg]
    cases tested : Apply.solve fn arg with
    | none => exact ⟨Apply.packet fn arg input output,by simp [Impl.applyRecovered,Impl.recoveredApplication,tested,fastEnough]⟩
    | some result => exact ⟨result,by simp [Impl.applyRecovered,Impl.recoveredApplication,tested]⟩

/-- No arrow-head or closed-packet premise is needed for the semantic
fallback application packet. For actual returned children, a declarative
application provides a finite model of that packet and a result below the
declared type. This separates the whole remaining search obligation. -/
theorem general_application_packet_has_model (env : Env) (ef ea : Expr) (fn arg : Scheme)
    (readFn : Impl.infer env ef = .ok fn) (readArg : Impl.infer env ea = .ok arg)
    (out : MonoTy) (typed : Typing env (.app ef ea) out) :
    ∃ u, (BoundedCall.packet fn arg).Instance u ∧ Subtype u out := by
  obtain ⟨d,result,typedF,checkedA,resultBelow⟩ := exposedCall typed
  obtain ⟨source,typedA,sourceFits⟩ := negativeAtRoot env checkedA rfl
  obtain ⟨fnT,fnModel,fnBelow⟩ := returned_is_principal env ef fn readFn (.arrow d result) typedF
  obtain ⟨argT,argModel,argBelow⟩ := returned_is_principal env ea arg readArg source typedA
  exact ⟨result,BoundedCall.pack fn arg fnT argT d result fnModel argModel fnBelow
    (argBelow CastTable.empty d sourceFits),resultBelow⟩

theorem complete_application_of_finite_search (env : Env) (ef ea : Expr) (fn arg : Scheme)
    (readFn : Impl.infer env ef = .ok fn) (readArg : Impl.infer env ea = .ok arg)
    (search : (∃ t, (BoundedCall.packet fn arg).Instance t) →
      LexicalWitness.hasWitness (BoundedCall.packet fn arg) = true)
    (out : MonoTy) (typed : Typing env (.app ef ea) out) :
    ∃ scheme, Impl.infer env (.app ef ea) = .ok scheme := by
  obtain ⟨u,model,_⟩ := general_application_packet_has_model env ef ea fn arg readFn readArg out typed
  have hit := search ⟨u,model⟩
  cases base : Impl.inferBase env (.app ef ea) with
  | ok s => exact ⟨s,Impl.keepBase env _ _ base⟩
  | error why =>
    rw [Impl.infer_app_after_base_error _ _ _ _ base,readFn,readArg]
    cases simple : Apply.solve fn arg with
    | some answer => exact ⟨answer,by simp [Impl.applyRecovered,Impl.recoveredApplication,simple]⟩
    | none =>
      cases easy : Impl.guidedApplication fn arg with
      | some answer => exact ⟨answer,by simp [Impl.applyRecovered,Impl.recoveredApplication,simple,easy]⟩
      | none => exact ⟨BoundedCall.packet fn arg,by simp [Impl.applyRecovered,Impl.recoveredApplication,simple,easy,hit]⟩

/-- All branch packets are built from the actual branch inferences. Once
the validated branch scopes are covered, union packaging adds no additional
search obligation of its own. -/
theorem enum_arms_complete (env : Env) (family : Nat) (arms : List (Pattern × Expr))
    (planning : ∀ arm ∈ arms, ∃ codes, ClosedCase.plan env family arm.1 = some codes)
    (continueBranch : ∀ arm ∈ arms, ∀ codes, ClosedCase.plan env family arm.1 = some codes →
      ∀ out, Typing (ClosedCase.extend env codes) arm.2 out →
        ∃ s, Impl.infer (ClosedCase.extend env codes) arm.2 = .ok s)
    (out : MonoTy)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) arms out) :
    ∃ s, Impl.inferEnumArms env family arms = .ok s := by
  induction arms with
  | nil => exact ⟨ClosedCase.initial,by rw [Impl.inferEnumArms]⟩
  | cons arm tail ih =>
    rcases arm with ⟨pat,body⟩
    obtain ⟨tags,planned⟩ := planning (pat,body) List.mem_cons_self
    have bodyTyped := ClosedCase.covered_arm typed pat body List.mem_cons_self tags planned
    obtain ⟨head,first⟩ := continueBranch (pat,body) List.mem_cons_self tags planned out bodyTyped
    have tailTyped : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) tail out := by
      cases typed with
      | cons binds bodyTyped remaining => exact remaining
    obtain ⟨rest,next⟩ := ih (fun arm h => planning arm (List.mem_cons_of_mem _ h))
      (fun arm h => continueBranch arm (List.mem_cons_of_mem _ h)) tailTyped
    refine ⟨ClosedCase.join head rest,?_⟩
    rw [Impl.inferEnumArms]
    have headPlanned : ClosedCase.plan env family pat = some tags := planned
    have bodyFound : Impl.infer (ClosedCase.extend env tags) body = .ok head := first
    simp [headPlanned,bodyFound,next]

/-- Completeness of the entire wildcard-only multi-arm case rule,
assuming only the ordinary induction hypotheses for its children.
No emitted-packet shape, successful witness search, or nominal
scrutinee is required. The existing arm compiler is reused. -/
theorem complete_wildcard_case (env : Env) (src : Expr) (first second : Pattern × Expr)
    (tail : List (Pattern × Expr))
    (all : DefaultCase.nonemptyWildcards (first::second::tail) = true)
    (sourceIH : ∀ t, Typing env src t → ∃ s, Impl.infer env src = .ok s)
    (armIH : ∀ arm ∈ first::second::tail, ∀ t,
      Typing env arm.2 t → ∃ s, Impl.infer env arm.2 = .ok s)
    (target : MonoTy) (typed : Typing env (.caseE src (first::second::tail)) target) :
    ∃ s, Impl.infer env (.caseE src (first::second::tail)) = .ok s := by
  let arms := first::second::tail
  let source := Expr.caseE src arms
  have only : DefaultCase.allWildcards arms = true := DefaultCase.nonemptyWildcards_all all
  obtain ⟨input,armOut,typedSrc,typedArms,_⟩ := SingleCase.case_view env src arms target typed
  obtain ⟨root,gotRoot⟩ := sourceIH input typedSrc
  have nominal : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal 0) arms armOut :=
    DefaultCase.retarget_wildcards only typedArms
  have planned : ∀ arm ∈ arms, ∃ codes, ClosedCase.plan env 0 arm.1 = some codes := by
    intro arm member
    exact ⟨[],by rw [DefaultCase.wildcard_of_member only arm member]; rfl⟩
  have childComplete : ∀ arm ∈ arms, ∀ codes, ClosedCase.plan env 0 arm.1 = some codes →
      ∀ out, Typing (ClosedCase.extend env codes) arm.2 out →
        ∃ s, Impl.infer (ClosedCase.extend env codes) arm.2 = .ok s := by
    intro arm member codes selected out subtype
    rw [DefaultCase.wildcard_of_member only arm member] at selected
    have empty : codes = [] := (Option.some.inj selected).symm
    subst codes
    have envEq : ClosedCase.extend env [] = env := by cases env; rfl
    rw [envEq] at subtype ⊢
    exact armIH arm member out subtype
  obtain ⟨result,ran⟩ := enum_arms_complete env 0 arms planned childComplete armOut nominal
  cases base : Impl.inferBase env source with
  | ok s => exact ⟨s,Impl.keepBase env source s base⟩
  | error why =>
    cases why
    refine ⟨result,?_⟩
    have boundary : Impl.enumBoundary arms = true := by
      rcases first with ⟨p,b⟩
      cases p <;> rfl
    rw [Impl.infer_enum_case env src arms boundary base]
    simpa [Impl.enumRoute,gotRoot,all,arms] using ran

theorem complete_direct_enum_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (family : Nat) (root : Scheme)
    (recognized : Impl.enumBoundary arms = true)
    (sourceAccepted : Impl.infer env source = .ok root)
    (sourceHead : root.body = .nominal family)
    (header : ClosedCase.header env family arms = true)
    (planning : ∀ arm ∈ arms, ∃ codes, ClosedCase.plan env family arm.1 = some codes)
    (continueBranch : ∀ arm ∈ arms, ∀ codes, ClosedCase.plan env family arm.1 = some codes →
      ∀ out, Typing (ClosedCase.extend env codes) arm.2 out →
        ∃ s, Impl.infer (ClosedCase.extend env codes) arm.2 = .ok s)
    (target : MonoTy) (typed : Typing env (.caseE source arms) target) :
    ∃ s, Impl.infer env (.caseE source arms) = .ok s := by
  obtain ⟨input,out,_,armsTyped,_⟩ := SingleCase.case_view env source arms target typed
  have fam := ClosedCase.input_family family header armsTyped
  subst input
  obtain ⟨result,ok⟩ := enum_arms_complete env family arms planning continueBranch out armsTyped
  refine ⟨result,?_⟩
  rw [Impl.infer_enum_case _ _ _ recognized (Impl.base_tagged_case _ _ _
    (MixedMono.header_has_family env family header))]
  simp [Impl.enumRoute,sourceAccepted,sourceHead,header,ok,Impl.not_default_only_if_tagged env family arms header]


/-- When the non-nominal source and inferred branches form a closed packet,
the exact restricted checker discharges the attachment witness.  The proof
does not require any search-completeness claim for symbolic assignments. -/
theorem complete_closed_enum_attachment (env : Env) (src : Expr) (arms : List (Pattern × Expr))
    (family : Nat) (source branches : Scheme)
    (recognized : Impl.enumBoundary arms = true)
    (sourceAccepted : Impl.infer env src = .ok source)
    (nonNominal : ∀ f, source.body ≠ .nominal f)
    (familyFound : ClosedCase.firstFamily arms = some family)
    (header : ClosedCase.header env family arms = true)
    (armsAccepted : Impl.inferEnumArms env family arms = .ok branches)
    (closed : (ClosedCase.attached family branches source).parameters = 0)
    (shape : ClosedBounds.SupportedAt (ClosedCase.attached family branches source)
      (LexicalWitness.proposal (ClosedCase.attached family branches source)))
    (target : MonoTy) (typed : Typing env (.caseE src arms) target) :
    Impl.infer env (.caseE src arms) = .ok (ClosedCase.attached family branches source) := by
  obtain ⟨input,armOut,typedSrc,typedArms,_⟩ := SingleCase.case_view env src arms target typed
  have same := ClosedCase.input_family family header typedArms
  subst input
  obtain ⟨u,inSrc,below⟩ := returned_is_principal env src source sourceAccepted _ typedSrc
  have covered : ∀ arm ∈ arms, ∀ localEnv, Covered localEnv arm.2 := by
    intro arm _ localEnv scheme found t typed
    exact returned_is_principal localEnv arm.2 scheme found t typed
  obtain ⟨v,inBranches,_⟩ :=
    enumArmsCoverage env family arms covered branches armsAccepted armOut typedArms
  have self : Accepts CastTable.empty (.nominal family) (.nominal family) := by
    intro k q ready
    cases k <;> cases q <;> exact ready
  have existsModel : (ClosedCase.attached family branches source).Instance v :=
    ClosedCase.attach_pack family branches source v u inBranches inSrc (below CastTable.empty _ self)
  have witness := (ClosedBounds.closed_scheme_exact _ closed shape).mpr ⟨v,existsModel⟩
  have selected : Impl.enumSymbolic env arms source (fun f => Impl.inferEnumArms env f arms) =
      .ok (ClosedCase.attached family branches source) := by
    simp [Impl.enumSymbolic,familyFound,header,armsAccepted,ClosedCase.tryAttach,witness]
  rw [Impl.infer_enum_case _ _ _ recognized (Impl.base_tagged_case _ _ _
    (MixedMono.header_has_family env family header)),sourceAccepted]
  unfold Impl.enumRoute
  simp only [Impl.not_default_only_if_tagged env family arms header, Bool.false_eq_true, ite_false]
  cases found : source.body <;> try simpa only [found] using selected


/-- Definite support is a property of the actual written packet, not a
positive judgement supplied by the caller. -/
def CommonDecides (packet : Scheme) : Prop :=
  (ConstraintLanguage.checkWrittenOutputGraph packet).isSome = true

theorem common_decides_witness (packet : Scheme) (ready : CommonDecides packet)
    (inhabited : ∃ u, packet.Instance u) : LexicalWitness.hasWitness packet = true := by
  cases read : ConstraintLanguage.checkWrittenOutputGraph packet with
  | none => simp [CommonDecides,read] at ready
  | some answer =>
    have yes := (ConstraintLanguage.check_written_output_graph_exact packet answer read).mpr inhabited
    exact (LexicalWitness.decided_common packet answer read).2.trans yes

/-- The actual public field equation keeps its original scheme preference.
If it needs the fresh-result packet, any definite graph answer is enough:
the typed source and its actual principal scheme rule out a negative answer. -/
theorem complete_common_field (env : Env) (source : Expr) (label : Nat) (s : Scheme)
    (receiver : Impl.infer env source = .ok s)
    (ready : (Records.project s label).isSome = true ∨ CommonDecides (Records.bounded s label))
    (t : MonoTy) (typed : Typing env (.field source label) t) :
    ∃ out, Impl.infer env (.field source label) = .ok out := by
  rw [Impl.infer_field_eq,receiver]
  cases direct : Records.project s label with
  | some out => exact ⟨out,by simp [Impl.select,direct]⟩
  | none =>
    have decision : CommonDecides (Records.bounded s label) := by
      simpa [direct] using ready
    obtain ⟨u,inst,_⟩ := projection_packet_has_model env source label s receiver t typed
    have witness := common_decides_witness _ decision ⟨u,inst⟩
    exact ⟨Records.bounded s label,by simp [Impl.select,direct,witness]⟩

/-- The open application packet already used by the actual entry needs
neither syntactic arrow shape nor a closed candidate model. The two
actual returned schemes yield its model by principality. -/
theorem complete_common_application (env : Env) (ef ea : Expr) (fn arg : Scheme)
    (readFn : Impl.infer env ef = .ok fn) (readArg : Impl.infer env ea = .ok arg)
    (ready : CommonDecides (BoundedCall.packet fn arg))
    (out : MonoTy) (typed : Typing env (.app ef ea) out) :
    ∃ scheme, Impl.infer env (.app ef ea) = .ok scheme :=
  complete_application_of_finite_search env ef ea fn arg readFn readArg
    (common_decides_witness _ ready) out typed

/-- Turn definite support of the original lexical packet into
completeness of the actual entry. The faster existing success keeps
its precedence; this theorem does not swap the returned scheme. -/
theorem complete_common_lexical (env : Env) (expr : Expr) (s : Scheme)
    (emitted : Lexical.generate env expr = some s) (ready : CommonDecides s)
    (t : MonoTy) (typed : Typing env expr t) :
    ∃ result, Impl.infer env expr = .ok result := by
  obtain ⟨u,m,_⟩ := LexicalCoverage.lexical_packet_covers env expr s t emitted typed
  have witness := common_decides_witness s ready ⟨u,m⟩
  have leg : LexicalWitness.run env expr = some s := by simp [LexicalWitness.run,emitted,witness]
  cases fast : Impl.inferFast env expr with
  | ok out => exact ⟨out,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
  | error reason =>
    have kept := AliasRoutes.certifiedLexical_retains_original env expr s leg
    exact ⟨s,Impl.keepBase _ _ _ (by simp only [Impl.inferBase,fast,kept])⟩

/-- The remaining solver obligation for this structural fragment is
definiteness on its actual packets. Local lexical stepping, records,
fields and calls all close at the original public entry, so programs
can mix these rules without selecting an alternative returned scheme. -/
inductive CommonReady (env : Env) : Expr → Prop
  | lexical {e} {packet} : Lexical.generate env e = some packet →
      CommonDecides packet → CommonReady env e
  | literal (lit : Literal) : CommonReady env (.lit lit)
  | constructor (family tag : Nat) : CommonReady env (.ctor family tag)
  | recordOf (fields : List (Nat × Expr)) :
      (∀ f ∈ fields, CommonReady env f.2) → CommonReady env (.record fields)
  | fieldOf (source : Expr) (l : Nat) : CommonReady env source →
      (∀ s, Impl.infer env source = .ok s →
        (Records.project s l).isSome = true ∨ CommonDecides (Records.bounded s l)) →
      CommonReady env (.field source l)
  | application (f a : Expr) : CommonReady env f → CommonReady env a →
      (∀ fs as_, Impl.infer env f = .ok fs → Impl.infer env a = .ok as_ →
        CommonDecides (BoundedCall.packet fs as_)) →
      CommonReady env (.app f a)

theorem complete_on_common_ready (env : Env) (expr : Expr) (supported : CommonReady env expr)
    (target : MonoTy) (typed : Typing env expr target) :
    ∃ s, Impl.infer env expr = .ok s := by
  induction supported generalizing target with
  | lexical emitted ready => exact complete_common_lexical _ _ _ emitted ready _ typed
  | literal lit =>
    exact ⟨Impl.literalScheme lit,Impl.keepBase _ _ _ rfl⟩
  | constructor family tag =>
    exact Impl.complete_on_constructor _ _ _ _ typed
  | recordOf fields child ih => exact complete_record _ _ _ typed (fun e seen t h => ih e seen t h)
  | fieldOf source l _ supports ih =>
    obtain ⟨d,derivation,_⟩ := field_source_typed env source l target typed
    obtain ⟨s,hit⟩ := ih _ derivation
    exact complete_common_field _ _ _ _ hit (supports s hit) _ typed
  | application f a _ _ supports fIH aIH =>
    obtain ⟨input,output,typedFn,typedArg,_⟩ := exposedCall typed
    obtain ⟨source,typedArg,_⟩ := negativeAtRoot env typedArg rfl
    obtain ⟨fs,fnRead⟩ := fIH _ typedFn
    obtain ⟨as_,argRead⟩ := aIH _ typedArg
    exact complete_common_application _ _ _ _ _ fnRead argRead (supports _ _ fnRead argRead) _ typed

theorem actual_complete_and_principal_on_common_ready (env : Env) (expr : Expr)
    (supported : CommonReady env expr) (target : MonoTy) (typed : Typing env expr target) :
    ∃ scheme u, Impl.infer env expr = .ok scheme ∧ scheme.Instance u ∧ Subtype u target := by
  obtain ⟨scheme,returned⟩ := complete_on_common_ready env expr supported target typed
  obtain ⟨u,inst,lower⟩ := returned_is_principal _ _ _ returned _ typed
  exact ⟨scheme,u,returned,inst,lower⟩

/-- Compare principal families, not a chosen type or the written scheme.
The original runtime answer remains the one returned by `Impl.infer`. -/
theorem actual_core_same_upper_types (env : Env) (e : Expr) (actual packet : Scheme)
    (returned : Impl.infer env e = .ok actual) (emitted : Lexical.generateCore env e = some packet)
    (target : MonoTy) :
    (∃ u, actual.Instance u ∧ Subtype u target) ↔
      (∃ u, packet.Instance u ∧ Subtype u target) := by
  constructor
  · rintro ⟨u,member,compare⟩
    have typed := (Impl.implemented_returns_are_sound env e actual returned).2 u member
    obtain ⟨v,witness,least⟩ := LexicalCoverage.core_packet_covers env e packet u emitted typed
    exact ⟨v,witness,Order.subtype_trans least compare⟩
  · rintro ⟨u,member,compare⟩
    have typed := Lexical.generated_core_sound env e packet emitted u member
    obtain ⟨v,witness,least⟩ := returned_is_principal env e actual returned u typed
    exact ⟨v,witness,Order.subtype_trans least compare⟩

/-- An exact negative answer for the core packet forbids a successful
answer from the actual public entry, including its composition route. -/
theorem actual_rejects_on_core_negative (env : Env) (e : Expr)
    (read : LexicalCoverage.decideGeneratedCore env e = some false) :
    ∀ s, Impl.infer env e ≠ .ok s := by
  intro s hit
  obtain ⟨t,has⟩ := (Impl.implemented_returns_are_sound env e s hit).1
  have typed := (Impl.implemented_returns_are_sound env e s hit).2 t has
  exact Bool.false_ne_true
    ((LexicalCoverage.decide_generated_core_exact env e false read).mpr ⟨t,typed⟩)

theorem fixed_statement_reduces_to_actual_completeness :
    (Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer) ↔ Complete Impl.infer := by
  exact ⟨fun h => h.2.1,fun complete => ⟨Impl.implemented_returns_are_sound,complete,principal_if_complete complete⟩⟩

/-- All clauses are shape checks, not satisfiability checks. Read the
common output network, the joint field/call graph, or the residual after
satisfiability-preserving normalization. -/
def AcceptedBoundedLanguage (s : Scheme) : Prop :=
  (ConstraintLanguage.readOutputNetwork (ConstraintLanguage.prepareOutputDecision s)).isSome = true ∨
  FiniteRecordNetwork.canonicalOutputGrammar s = true ∨
  ∀ r, GraphNormalize.working s = some r → GraphNormalize.exactOutputGrammar r = true

theorem accepted_bounded_language_succeeds (s : Scheme)
    (grammar : AcceptedBoundedLanguage s) (model : ∃ t, s.Instance t) :
    LexicalWitness.hasWitness s = true := by
  rcases grammar with common | joint | normalized
  · cases read : ConstraintLanguage.readOutputNetwork (ConstraintLanguage.prepareOutputDecision s) with
    | none => simp only [read,Option.isSome_none,Bool.false_eq_true] at common
    | some graph =>
      have decided : ConstraintLanguage.checkWrittenOutputGraph s =
          some (ConstraintLanguage.checkOutputNetwork graph) := by
        unfold ConstraintLanguage.checkWrittenOutputGraph
        dsimp only
        rw [read]
      have yes := (ConstraintLanguage.check_written_output_graph_exact s _ decided).mpr model
      rw [yes] at decided
      exact (LexicalWitness.decided_common s true decided).2
  · have known := FiniteRecordNetwork.canonical_output_grammar_decides s joint
    have pass := (ConstraintLanguage.canonical_outputs_exact s _ known).mpr model
    rw [pass] at known
    have decided := ConstraintLanguage.check_written_output_graph_covers_canonical s true known
    exact (LexicalWitness.decided_common s true decided).2
  · have proved := GraphNormalize.output_grammar_accepts s normalized model
    cases direct : LexicalWitness.exactGraph s with
    | none => exact LexicalWitness.decided_normalized _ true direct proved
    | some verdict =>
      cases verdict
      · exact False.elim (LexicalWitness.exact_graph_negative s direct model)
      · exact LexicalWitness.decided_original _ true direct


private theorem complete_mixed_lambda_from_model_policy (env : Env) (body : Expr)
    (form : MixedMono.Plain env [] (.lam body))
    (policy : ∀ p : Lexical.Packet (MixedMono.bodyWidth env (.lam body)),
      MixedMono.emit env (MixedMono.bank env (.lam body)) [] 0 (.lam body) = some p →
      let s : Scheme := ⟨MixedMono.bodyWidth env (.lam body),p.bounds,p.body⟩
      (∃ t, s.Instance t) → LexicalWitness.hasWitness s = true)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  let src := Expr.lam body
  obtain ⟨pack,v,read,closed,member,_⟩ :=
    MixedMono.typed_plain_has_ground_model env src target form typed
  let packet : Scheme := ⟨MixedMono.bodyWidth env src,pack.bounds,pack.body⟩
  have ready : LexicalWitness.hasWitness packet = true := policy pack read ⟨v,member⟩
  have mixed : MixedMono.runLexical env src = some packet := by
    simp [MixedMono.runLexical,read,closed,packet,ready]
  obtain ⟨lexical,got⟩ := AliasRoutes.lexical_succeeds_of_mixed_lambda env body packet mixed
  have result : ∃ actual, Impl.infer env src = .ok actual := by
    cases fast : Impl.inferFast env src with
    | ok out => exact ⟨out,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error why =>
      refine ⟨lexical,Impl.keepBase _ _ _ ?_⟩
      simp only [Impl.inferBase,fast,AliasRoutes.certifiedLexical_eq,src,got]
  obtain ⟨actual,hit⟩ := result
  obtain ⟨u,one,lower⟩ := returned_is_principal _ _ _ hit target typed
  exact ⟨actual,u,hit,one,lower⟩

/-- For a syntactically plain mixed lambda the emitter cannot fail to
produce the packet of a declarative typing. Its only remaining
hypothesis is admission to the proved written constraint language;
neither an emitted model nor a checked candidate is supplied. -/
theorem complete_mixed_lambda_on_output_language (env : Env) (body : Expr)
    (form : MixedMono.Plain env [] (.lam body))
    (language : ∀ p : Lexical.Packet (MixedMono.bodyWidth env (.lam body)),
      MixedMono.emit env (MixedMono.bank env (.lam body)) [] 0 (.lam body) = some p →
      AcceptedBoundedLanguage ⟨MixedMono.bodyWidth env (.lam body),p.bounds,p.body⟩)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_from_model_policy env body form _ target typed
  intro p emitted
  exact accepted_bounded_language_succeeds _ (language p emitted)

#print axioms complete_mixed_lambda_on_output_language

/-- Accept either the established output language or the existing signed
closure's syntactic admission. No successful emitted assignment or
solver outcome occurs in this hypothesis. -/
def AdmittedWrittenLanguage (s : Scheme) : Prop :=
  AcceptedBoundedLanguage s ∨ ConstraintLanguage.signedWrittenGrammar s = true

theorem admitted_written_language_succeeds (s : Scheme)
    (admitted : AdmittedWrittenLanguage s) (model : ∃ t, s.Instance t) :
    LexicalWitness.hasWitness s = true := by
  rcases admitted with known | signed
  · exact accepted_bounded_language_succeeds s known model
  · obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp
      (ConstraintLanguage.signed_written_grammar_decides s signed)
    have yes : b = true := (ConstraintLanguage.check_written_output_graph_exact s _ h).mpr model
    rw [yes] at h
    exact (LexicalWitness.decided_common s true h).2

/-- The principal instance is from the actual public return, not from
the temporary relay graph or the candidate used to check its constraints. -/
theorem complete_mixed_lambda_on_written_language (env : Env) (body : Expr)
    (form : MixedMono.Plain env [] (.lam body))
    (language : ∀ p : Lexical.Packet (MixedMono.bodyWidth env (.lam body)),
      MixedMono.emit env (MixedMono.bank env (.lam body)) [] 0 (.lam body) = some p →
      AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam body),p.bounds,p.body⟩)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_from_model_policy env body form _ target typed
  intro p emitted
  exact admitted_written_language_succeeds _ (language p emitted)

#print axioms admitted_written_language_succeeds
#print axioms complete_mixed_lambda_on_written_language

/-- Source-only grammar. A wire starts at a lambda input, then performs
arbitrarily nested calls or projections; a call may also use a literal.
The grammar is never consulted by the executable inference routine. -/
inductive PortSpine (depth : Nat) : Expr → Prop
  | input (i : Nat) (bound : i < depth) : PortSpine depth (.var i)
  | field {a : Expr} (src : PortSpine depth a) (label : Nat) : PortSpine depth (.field a label)
  | call {f a : Expr} (fn : PortSpine depth f) (arg : PortSpine depth a) : PortSpine depth (.app f a)
  | literalCall {f : Expr} (fn : PortSpine depth f) (lit : Literal) : PortSpine depth (.app f (.lit lit))

inductive PortBody : Nat → Expr → Prop
  | wire {depth : Nat} {e : Expr} (src : PortSpine depth e) : PortBody depth e
  | lambda {depth : Nat} {e : Expr} (src : PortBody (depth+1) e) : PortBody depth (.lam e)
  | letMono {depth : Nat} {rhs body : Expr} (source : PortSpine depth rhs)
      (computed : rhs.isValue = false) (rest : PortBody (depth+1) body) :
      PortBody depth (.letE rhs body)

private theorem port_spine_input_branch {d : Nat} {e : Expr} (form : PortSpine d e)
    (flags : List Bool) : MixedMono.directInput flags e = true ∨ MixedMono.tailInput flags e = false := by
  induction form with
  | input i bound =>
    cases h : flags[i]?.getD false <;> simp [MixedMono.directInput,MixedMono.tailInput,FieldDemand.root,h]
  | field _ label ih =>
    simpa only [MixedMono.directInput,MixedMono.tailInput,FieldDemand.root] using ih
  | call => exact .inr rfl
  | literalCall => exact .inr rfl

private theorem port_spine_plain {d : Nat} {e : Expr} (form : PortSpine d e)
    (env : Env) (flags : List Bool) (count : flags.length = d) : MixedMono.Plain env flags e := by
  induction form with
  | input i h => exact (show i<flags.length+env.locals.length by omega)
  | field _ _ ih => exact ih
  | call _ arg a b =>
    obtain direct | ordinary := port_spine_input_branch arg flags
    · exact ⟨a,.inl direct⟩
    · exact ⟨a,.inr ⟨ordinary,b⟩⟩
  | literalCall fn lit ih => exact ⟨ih,.inr ⟨rfl,True.intro⟩⟩

private theorem port_body_plain {d : Nat} {e : Expr} (form : PortBody d e)
    (env : Env) (flags : List Bool) (count : flags.length = d) : MixedMono.Plain env flags e := by
  induction form generalizing flags with
  | wire src => exact port_spine_plain src env flags count
  | lambda src ih => exact ih (true::flags) (by simp [count])
  | letMono source computed rest ih =>
    exact ⟨computed,port_spine_plain source env flags count,ih (false::flags) (by simp [count])⟩

private def AllPortFrames {n : Nat} (frames : List (MixedMono.Frame n)) : Prop :=
  ∀ item ∈ frames, (∃ d, item = .input d) ∨ (∃ i, item = .mono (.param i))

private theorem push_port_frames {n : Nat} (frames : List (MixedMono.Frame n))
    (all : AllPortFrames frames) : AllPortFrames (MixedMono.pushInput frames) := by
  intro item mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact .inl ⟨0,rfl⟩
  · obtain ⟨previous,seen,rfl⟩ := List.mem_map.mp old
    rcases all previous seen with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact .inl ⟨i+1,rfl⟩
    · exact .inr ⟨i,rfl⟩

private theorem add_mono_port {n : Nat} (frames : List (MixedMono.Frame n))
    (all : AllPortFrames frames) (x : Ty (Fin n) .producer) (i : Fin n)
    (head : x = .param i) : AllPortFrames (.mono x::frames) := by
  intro item mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .inr ⟨i,congrArg MixedMono.Frame.mono head⟩
  · exact all item tail

private def PortPacket {n : Nat} (p : Lexical.Packet n) : Prop :=
  ∃ i, p.body = .param i ∧ ∀ b ∈ p.bounds, ConstraintLanguage.PortRow b

private theorem port_call_packet {n : Nat} {fn : Lexical.Packet n} (shape : PortPacket fn)
    (input output : Fin n) (bounds : List (Bound (Fin n))) (needs : List (Lexical.Need n))
    (forms : ∀ b ∈ bounds, ConstraintLanguage.PortRow b) :
    PortPacket (Lexical.call fn input output bounds needs) := by
  obtain ⟨i,head,old⟩ := shape
  refine ⟨output,rfl,?_⟩
  intro b member
  simp only [Lexical.call,List.mem_cons,List.mem_append] at member
  rcases member with (rfl | previous) | new
  · rw [head]; exact .call i input output
  · exact old b previous
  · exact forms b new

private theorem port_emitted_call {n : Nat} (env : Env) (bank start : Nat)
    (frames : List (MixedMono.Frame n)) (fn arg : Expr) (p : Lexical.Packet n)
    (validFn : ∀ q, MixedMono.emit env bank frames (start+2) fn = some q → PortPacket q)
    (validArg : ∀ q i, MixedMono.emit env bank frames (start+2+MixedMono.width bank fn) arg = some q →
      (∀ b ∈ q.bounds, ConstraintLanguage.PortRow b) ∧
      ConstraintLanguage.PortRow (.accepts q.body (.param i)))
    (emitted : MixedMono.emit env bank frames start (.app fn arg) = some p) :
    PortPacket p := by
  rw [MixedMono.emit] at emitted
  by_cases room : start+1<n
  · rw [dite_eq_left room] at emitted
    cases first : MixedMono.emit env bank frames (start+2) fn with
    | none => simp [first] at emitted
    | some read =>
      rw [first] at emitted
      cases direct : MixedMono.demandRoot frames arg with
      | some index =>
        simp only [direct,Option.some.injEq] at emitted
        rw [← emitted]
        apply port_call_packet (validFn _ first)
        simp
      | none =>
        by_cases bad : MixedMono.tailInput (frames.map MixedMono.Frame.isInput) arg = true
        · simp [direct,bad] at emitted
        · simp only [direct,ite_eq_right bad] at emitted
          cases next : MixedMono.emit env bank frames (start+2+MixedMono.width bank fn) arg with
          | none => simp [next] at emitted
          | some q =>
            simp only [next,Option.map_some,Option.some.injEq] at emitted
            rw [← emitted]
            apply port_call_packet (validFn _ first)
            intro b known
            obtain ⟨other,link⟩ := validArg q ⟨start,by omega⟩ next
            rcases List.mem_cons.mp known with rfl | remain
            · exact link
            · exact other b remain
  · rw [dite_eq_right room] at emitted
    contradiction

private theorem port_spine_emitted {n d : Nat} {e : Expr} (form : PortSpine d e)
    (env : Env) (bank : Nat) (frames : List (MixedMono.Frame n)) (count : frames.length = d)
    (all : AllPortFrames frames) :
    ∀ start p, MixedMono.emit env bank frames start e = some p → PortPacket p := by
  induction form with
  | input i bound =>
    intro start p built
    have inScope : i < frames.length := by omega
    rw [MixedMono.emit,List.getElem?_eq_getElem inScope] at built
    rcases all frames[i] (List.getElem_mem inScope) with ⟨k,h⟩ | ⟨k,h⟩
    · rw [h] at built
      by_cases room : start<n
      · simp only [dite_eq_left room,Option.some.injEq] at built
        subst p
        exact ⟨⟨start,room⟩,rfl,by simp⟩
      · simp [room] at built
    · simp only [h,Option.some.injEq] at built
      subst p
      exact ⟨k,rfl,by simp⟩
  | @field child src label ih =>
    intro start p built
    rw [MixedMono.emit] at built
    by_cases room : start<n
    · rw [dite_eq_left room] at built
      cases read : MixedMono.emit env bank frames (start+1) child with
      | none => simp [read] at built
      | some part =>
        simp only [read,Option.map_some,Option.some.injEq] at built
        subst p
        obtain ⟨i,head,old⟩ := ih _ _ read
        refine ⟨⟨start,room⟩,rfl,?_⟩
        intro b present
        simp only [Lexical.projection,List.mem_cons] at present
        rcases present with rfl | previous
        · rw [head]; exact .field i ⟨start,room⟩ label
        · exact old b previous
    · simp [room] at built
  | call fn arg byFn byArg =>
    intro start p built
    apply port_emitted_call _ _ _ _ _ _ p (fun q => byFn _ q) ?_ built
    intro q i read
    obtain ⟨j,head,rows⟩ := byArg _ q read
    refine ⟨rows,?_⟩
    rw [head]; exact .demandRelay j i
  | literalCall fn lit ih =>
    intro start p built
    apply port_emitted_call _ _ _ _ _ _ p (fun q => ih _ q) ?_ built
    intro q i read
    rw [MixedMono.emit] at read
    cases read
    exact ⟨by simp,.supply i lit⟩

private theorem port_body_emitted {n d : Nat} {e : Expr} (form : PortBody d e)
    (env : Env) (bank : Nat) (frames : List (MixedMono.Frame n)) (count : frames.length = d)
    (all : AllPortFrames frames) :
    ∀ start p, MixedMono.emit env bank frames start e = some p →
      ∀ b ∈ p.bounds, ConstraintLanguage.PortRow b := by
  induction form generalizing frames with
  | wire src =>
    intro start p emitted
    obtain ⟨_,_,forms⟩ := port_spine_emitted src env bank frames count all start p emitted
    exact forms
  | @lambda depth e form ih =>
    intro start p emitted
    rw [MixedMono.emit] at emitted
    cases raw : MixedMono.emit env bank (MixedMono.pushInput frames) start e with
    | none => simp [raw] at emitted
    | some q =>
      simp only [raw,Option.map_some,Option.some.injEq] at emitted
      subst p
      have sizes : (MixedMono.pushInput frames).length = depth+1 := by
        simp [MixedMono.pushInput,count]
      exact ih _ sizes (push_port_frames _ all) start q raw
  | @letMono depth rhs body source computed tail ih =>
    intro start p emitted
    rw [MixedMono.emit] at emitted
    simp only [computed,Bool.false_eq_true,ite_false] at emitted
    cases read : MixedMono.emit env bank frames start rhs with
    | none => simp [read] at emitted
    | some first =>
      simp only [read] at emitted
      cases rest : MixedMono.emit env bank (.mono first.body::frames) (start+MixedMono.width bank rhs) body with
      | none => simp [rest] at emitted
      | some second =>
        simp only [rest,Option.map_some,Option.some.injEq] at emitted
        subst p
        obtain ⟨i,head,rows⟩ := port_spine_emitted source env bank frames count all start first read
        have sizes : (.mono first.body::frames : List (MixedMono.Frame n)).length = depth+1 := by
          simp [count]
        have later := ih _ sizes (add_mono_port _ all _ _ head) _ second rest
        intro b member
        simp only [MixedMono.joinLet,List.mem_append] at member
        exact member.elim (rows b) (later b)

/-- Here the actual emission language follows from source syntax alone.
Declaration typing provides the model; there is no graph-admission
hypothesis and no change to the returned principal scheme. -/
theorem complete_port_spine_lambda (env : Env) (body : Expr) (source : PortBody 1 body)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language env body
  · exact port_body_plain (.lambda source : PortBody 0 (.lam body)) env [] rfl
  · intro p written
    apply Or.inl
    apply Or.inl
    apply ConstraintLanguage.port_rows_admitted_after_preparation
    exact port_body_emitted (.lambda source : PortBody 0 (.lam body)) env _ [] rfl
      (by simp [AllPortFrames]) 0 p written
  · exact typed

#print axioms complete_port_spine_lambda

section RepeatedRecord
open ConstraintLanguage
private abbrev recFields (labels : List Nat) : List (Nat × Expr) :=
  labels.map (fun label => (label,.var 0))
abbrev repeatedRecordArgument (labels : List Nat) : Expr :=
  .lam (.app (.var 0) (.record (recFields labels)))

private theorem input_record_plain (env : Env) (labels : List Nat) :
    MixedMono.PlainRows env [true] (recFields labels) := by
  induction labels with
  | nil => trivial
  | cons label tail ih =>
    exact ⟨(show 0 < [true].length + env.locals.length by simp only [List.length_cons,List.length_nil]; omega),ih⟩

private theorem input_record_emitted {n : Nat} (env : Env) (bank : Nat)
    (labels : List Nat) :
    ∀ (start : Nat) (rows : Lexical.RowPacket n), 0<start →
      MixedMono.emitRows env bank [.input 0] start (recFields labels) = some rows →
      rows.bounds = [] ∧
        (∀ i ∈ ResidualComponents.rowVariables rows.shape, 0<i.val) ∧
        (∀ entry ∈ rows.needs, ∀ i ∈ ResidualComponents.variables entry.2, 0<i.val) := by
  induction labels with
  | nil =>
    intro start rows positive built
    change some (Lexical.rowNil n) = some rows at built
    cases built
    simp [Lexical.rowNil,ResidualComponents.rowVariables]
  | cons label labels ih =>
    intro start rows positive built
    simp only [recFields,List.map_cons,MixedMono.emitRows,MixedMono.emit,List.getElem?_cons_zero] at built
    by_cases room : start<n
    · simp only [dite_eq_left room] at built
      rw [MixedMono.width] at built
      cases tail : MixedMono.emitRows (n := n) env bank [.input 0] (start+max 1 bank)
          (labels.map (fun label => (label,.var 0))) with
      | none => simp [tail] at built
      | some rest =>
        simp only [tail,Option.map_some,Option.some.injEq] at built
        subst rows
        obtain ⟨bounds,shape,needs⟩ := ih _ rest (by omega) tail
        refine ⟨bounds,?_,?_⟩
        · intro i used
          simp only [Lexical.rowCons,ResidualComponents.rowVariables,ResidualComponents.variables,
            List.cons_append,List.nil_append,List.mem_cons] at used
          rcases used with rfl | seen
          · exact positive
          · exact shape i seen
        · intro entry seen i used
          simp only [Lexical.rowCons,List.cons_append,List.nil_append,List.mem_cons] at seen
          rcases seen with rfl | other
          · simp only [ResidualComponents.variables,List.mem_singleton] at used
            subst i
            exact positive
          · exact needs entry other i used
    · simp [room] at built

private theorem record_here_positive {n : Nat} (needs : List (Lexical.Need n))
    (positive : ∀ entry ∈ needs, ∀ i ∈ ResidualComponents.variables entry.2, 0<i.val) :
    ∀ d ∈ Lexical.here needs, ∀ i ∈ ResidualComponents.variables d, 0<i.val := by
  intro d there i used
  obtain ⟨⟨k,t⟩,seen,read⟩ := List.mem_filterMap.mp there
  cases k with
  | zero =>
    have eq : t=d := Option.some.inj read
    subst d
    exact positive (0,t) seen i used
  | succ _ => contradiction

private theorem record_meet_positive {n : Nat} (demands : List (Ty (Fin n) .demand))
    (positive : ∀ d ∈ demands, ∀ i ∈ ResidualComponents.variables d, 0<i.val) :
    ∀ i ∈ ResidualComponents.variables (Lexical.meet demands), 0<i.val := by
  induction demands with
  | nil => simp [Lexical.meet,ResidualComponents.variables]
  | cons d tail ih =>
    cases tail with
    | nil => exact positive d List.mem_cons_self
    | cons other rest =>
      intro i used
      simp only [Lexical.meet,ResidualComponents.variables,List.mem_append] at used
      rcases used with first | later
      · exact positive d List.mem_cons_self i first
      · exact ih (fun v seen => positive v (List.mem_cons_of_mem _ seen)) i later

/-- For arbitrary finite record width the known input index is absent
from the incoming value and returned body; the authoring window names
it only in the call row and the supplied argument row. -/
private theorem repeated_record_emits_admitted (env : Env) (labels : List Nat)
    (p : Lexical.Packet (MixedMono.bodyWidth env (repeatedRecordArgument labels)))
    (read : MixedMono.emit env (MixedMono.bank env (repeatedRecordArgument labels)) [] 0
      (repeatedRecordArgument labels) = some p) :
    (readOutputNetwork (prepareOutputDecision
      ⟨MixedMono.bodyWidth env (repeatedRecordArgument labels),p.bounds,p.body⟩)).isSome = true := by
  let source := repeatedRecordArgument labels
  let width := MixedMono.bodyWidth env source
  let bank := MixedMono.bank env source
  have big : 2 < width := by
    change 2 < 2 + max 1 bank + MixedMono.widths bank (recFields labels)
    have one : 1 ≤ max 1 bank := Nat.le_max_left _ _
    omega
  let i : Fin width := ⟨0,by omega⟩
  let f : Fin width := ⟨2,big⟩
  let out : Fin width := ⟨1,by omega⟩
  let frame : List (MixedMono.Frame width) := [.input 0]
  let stamp := 2 + max 1 bank
  have stampPos : 0 < stamp := by dsimp [stamp]; omega
  change MixedMono.emit env bank [] 0 (.lam (.app (.var 0) (.record (recFields labels)))) = some p at read
  have shape :
      MixedMono.emit env bank frame 0 (.app (.var 0) (.record (recFields labels))) =
        (MixedMono.emitRows env bank frame stamp (recFields labels)).map (fun rows =>
          Lexical.call ⟨.param f,[],[(0,.param f)]⟩ i out
            (.accepts (.record rows.shape) (.param i)::rows.bounds) rows.needs) := by
    have small : 1 < width := by omega
    simp [MixedMono.emit,frame,stamp,i,out,f,small,big,MixedMono.demandRoot,
      FieldDemand.root,MixedMono.tailInput,MixedMono.width,Lexical.RowPacket.asValue,Option.map_map,Function.comp_def]
  rw [MixedMono.emit] at read
  change (MixedMono.emit env bank frame 0 (.app (.var 0) (.record (recFields labels)))).map _ = some p at read
  rw [shape] at read
  cases opened : MixedMono.emitRows env bank frame stamp (recFields labels) with
  | none => simp [opened] at read
  | some rows =>
    simp only [opened,Option.map_some,Option.some.injEq] at read
    subst p
    obtain ⟨bare,fields,needs⟩ := input_record_emitted env bank labels _ rows stampPos opened
    let q := Lexical.call (⟨.param f,[],[(0,.param f)]⟩ : Lexical.Packet width)
      i out (.accepts (.record rows.shape) (.param i)::rows.bounds) rows.needs
    let s : Scheme := ⟨width,q.bounds,.arrow (Lexical.meet (Lexical.here q.needs)) q.body⟩
    change (readOutputNetwork (prepareOutputDecision s)).isSome = true
    have authored : s.bounds = [.subtype (.param f) (.arrow (.param i) (.param out)),
        .accepts (.record rows.shape) (.param i)] := by
      simp [s,q,Lexical.call,bare]
    have uses : ∀ entry ∈ q.needs, ∀ j ∈ ResidualComponents.variables entry.2, 0<j.val := by
      intro entry hit j belongs
      change entry ∈ rows.needs ++ [(0,.param f)] at hit
      rcases List.mem_append.mp hit with left | right
      · exact needs entry left j belongs
      · have eq : entry = (0,.param f) := List.mem_singleton.mp right
        subst entry
        simp only [ResidualComponents.variables,List.mem_singleton] at belongs
        subst j
        change 0<2
        decide
    have iFreeBody : i ∉ ResidualComponents.variables s.body := by
      simp only [s,q,Lexical.call,ResidualComponents.variables,List.mem_append,List.mem_singleton]
      intro bad
      rcases bad with entering | outEq
      · exact Nat.lt_irrefl _ (record_meet_positive _
          (record_here_positive _ uses) i entering)
      · have eq := congrArg Fin.val outEq
        contradiction
    have iFreeValue : i ∉ ResidualComponents.variables (.record rows.shape) :=
      fun used => Nat.lt_irrefl _ (fields i used)
    have noFn : f≠i := by intro eq; have same := congrArg Fin.val eq; contradiction
    have noOut : out≠i := by intro eq; have same := congrArg Fin.val eq; contradiction
    apply port_rows_with_isolated_ingress_admitted s
    intro b written
    rw [authored] at written
    simp only [List.mem_cons,List.not_mem_nil,or_false] at written
    rcases written with rfl | rfl
    · exact Or.inl (.call f i out)
    · exact Or.inr (isolated_ingress_of_two_rows _ _ _ _ _ authored iFreeBody iFreeValue noFn noOut)

theorem complete_repeated_record_argument (env : Env) (labels : List Nat) (target : MonoTy)
    (typed : Typing env (repeatedRecordArgument labels) target) :
    ∃ actual u, Impl.infer env (repeatedRecordArgument labels) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language env _
  · exact ⟨(show 0 < [true].length+env.locals.length by simp only [List.length_cons,List.length_nil]; omega),
      .inr ⟨rfl,input_record_plain env labels⟩⟩
  · intro p emitted
    exact Or.inl (Or.inl (repeated_record_emits_admitted env labels p emitted))
  · exact typed

#print axioms complete_repeated_record_argument
end RepeatedRecord

section AllocatedPortTree
open ConstraintLanguage

private abbrev tSlots {n : Nat} {p : Polarity} :=
  @ResidualComponents.variables n p

private def win {n : Nat} (start last : Nat) (i : Fin n) : Prop :=
  start ≤ i.val ∧ i.val < last

private theorem win_mono {n start last lo hi : Nat} {i : Fin n}
    (h : win start last i) (left : lo ≤ start) (right : last ≤ hi) : win lo hi i :=
  ⟨Nat.le_trans left h.1,Nat.lt_of_lt_of_le h.2 right⟩

/-- In addition to a contiguous owned interval, a packet may read an
explicit set of previously published binder-result ports. -/
private def support {n : Nat} (imports : List (Fin n)) (lo hi : Nat) (i : Fin n) : Prop :=
  win lo hi i ∨ i ∈ imports

private def Past {n : Nat} (imports : List (Fin n)) (lo : Nat) : Prop :=
  ∀ i ∈ imports, i.val < lo

private theorem support_mono {n a b lo hi : Nat} {i : Fin n} {imports : List (Fin n)}
    (h : support imports a b i) (left : lo ≤ a) (right : b ≤ hi) : support imports lo hi i :=
  h.imp (fun key => win_mono key left right) id

private theorem support_in_shift {n a b : Nat} {i : Fin n} {imports : List (Fin n)}
     (h : support imports a b i) (old : Past imports a) (ordered : a ≤ b) : i.val < b := by
  rcases h with active | earlier
  · exact active.2
  · exact Nat.lt_of_lt_of_le (old i earlier) ordered

private def PrivateSlot {n : Nat} (p : Lexical.Packet n) (i : Fin n) : Prop :=
  i ∉ tSlots p.body ∧
  ∀ need ∈ p.needs, i ∉ tSlots need.2

private def FlowRow {n : Nat} (start last : Nat) (p : Lexical.Packet n)
    (b : Bound (Fin n)) : Prop :=
  StructuralPortRow b ∨
  ∃ (i f out : Fin n) (a : Ty (Fin n) .producer),
    b = .accepts a (.param i) ∧ win start last i ∧
    (.subtype (.param f) (.arrow (.param i) (.param out)) : Bound (Fin n)) ∈ p.bounds ∧
    PrivateSlot p i ∧
    ∀ r ∈ p.bounds, CleanLocalInputRow i r

private structure Flow {n : Nat} (imports : List (Fin n)) (start last : Nat) (p : Lexical.Packet n) : Prop where
  body : ∀ i ∈ tSlots p.body, support imports start last i
  bounds : ∀ b ∈ p.bounds, ∀ i ∈ authoredRowSlots b, support imports start last i
  needs : ∀ need ∈ p.needs, ∀ i ∈ tSlots need.2, support imports start last i
  forms : ∀ b ∈ p.bounds, FlowRow start last p b

private theorem transfer_flow_row {n a b lo hi : Nat} {p q : Lexical.Packet n}
    (incl : ∀ r ∈ p.bounds, r ∈ q.bounds) (left : lo ≤ a) (right : b ≤ hi)
    (extra : ∀ i, win a b i → PrivateSlot p i → PrivateSlot q i)
    (safe : ∀ i, win a b i → PrivateSlot p i →
      ∀ r ∈ q.bounds, r ∉ p.bounds → CleanLocalInputRow i r)
    {r : Bound (Fin n)} (h : FlowRow a b p r) : FlowRow lo hi q r := by
  rcases h with row | ⟨i,f,out,v,e,key,call,priv,clean⟩
  · exact .inl row
  · refine .inr ⟨i,f,out,v,e,win_mono key left right,incl _ call,extra i key priv,?_⟩
    intro row found
    by_cases old : row ∈ p.bounds
    · exact clean row old
    · exact safe i key priv row found old

private theorem absent_left {n a b : Nat} {imports slots : List (Fin n)} {i : Fin n}
    (hi : i.val < b) (locality : ∀ j ∈ slots, support imports b a j)
    (notImported : i ∉ imports) : i ∉ slots := by
  intro h
  rcases locality i h with ⟨lo,_⟩ | imported
  · omega
  · exact notImported imported

private theorem absent_right {n a b : Nat} {imports slots : List (Fin n)} {i : Fin n}
    (hi : b ≤ i.val) (locality : ∀ j ∈ slots, support imports a b j)
    (notImported : i ∉ imports) : i ∉ slots := by
  intro h
  rcases locality i h with ⟨_,end_⟩ | imported
  · omega
  · exact notImported imported

private theorem past_absent {n lo : Nat} {imports : List (Fin n)} (old : Past imports lo)
    (i : Fin n) (bound : lo ≤ i.val) : i ∉ imports := by
  intro hit
  have impossible := old i hit
  omega

private theorem field_pull_slots {n : Nat} (e : Expr) (t : Ty (Fin n) .demand) :
    tSlots (FieldDemand.pull e t) = tSlots t := by
  cases e <;> try rfl
  case field a l =>
    rw [FieldDemand.pull,field_pull_slots]
    simp [FieldDemand.wrap,tSlots,ResidualComponents.variables,ResidualComponents.rowVariables]
termination_by structural e

private theorem slot_flow {n : Nat} (imports : List (Fin n)) (start stop : Nat) (i : Fin n)
    (inside : support imports start stop i)
    (needs : List (Lexical.Need n))
    (inWindow : ∀ need ∈ needs, ∀ j ∈ tSlots need.2, support imports start stop j) :
    Flow imports start stop ⟨.param i,[],needs⟩ := by
  refine ⟨?_,by simp,inWindow,by simp⟩
  simpa [tSlots,ResidualComponents.variables] using inside

private theorem record_meet_slots {n : Nat} (needs : List (Lexical.Need n)) (i : Fin n)
    (no : ∀ need ∈ needs, i ∉ tSlots need.2) :
    i ∉ tSlots (Lexical.meet (Lexical.here needs)) := by
  have all : ∀ d ∈ Lexical.here needs, i ∉ tSlots d := by
    intro d h
    obtain ⟨⟨k,v⟩,seen,picked⟩ := List.mem_filterMap.mp h
    cases k with
    | zero => cases picked; exact no (0,d) seen
    | succ k => contradiction
  generalize Lexical.here needs = ds at all
  clear no
  induction ds with
  | nil => simp [Lexical.meet,tSlots,ResidualComponents.variables]
  | cons d ds ih =>
    cases ds with
    | nil => exact all d (by simp)
    | cons e ds =>
      simpa only [Lexical.meet,tSlots,ResidualComponents.variables,List.mem_append,not_or] using
        And.intro (all d (by simp)) (ih (fun v seen => all v (List.mem_cons_of_mem _ seen)))

private theorem outer_has_source {n : Nat} {needs : List (Lexical.Need n)} {d : Lexical.Need n}
    (seen : d ∈ Lexical.outer needs) :
    ∃ src ∈ needs, src.2 = d.2 := by
  obtain ⟨⟨k,t⟩,present,read⟩ := List.mem_filterMap.mp seen
  cases k with
  | zero => contradiction
  | succ k =>
    have he : (k,t) = d := Option.some.inj read
    subst d
    exact ⟨(k+1,t),present,rfl⟩

private theorem abstract_flow {n lo hi : Nat} {ctx : List (Fin n)} (p : Lexical.Packet n)
    (body : Flow ctx lo hi p) :
    Flow ctx lo hi ⟨.arrow (Lexical.meet (Lexical.here p.needs)) p.body,p.bounds,Lexical.outer p.needs⟩ := by
  let q : Lexical.Packet n :=
    ⟨.arrow (Lexical.meet (Lexical.here p.needs)) p.body,p.bounds,Lexical.outer p.needs⟩
  refine ⟨?_,body.bounds,?_,?_⟩
  · intro i present
    change i ∈ tSlots (Lexical.meet (Lexical.here p.needs)) ++ tSlots p.body at present
    rcases List.mem_append.mp present with input | returned
    · by_cases source : ∃ need ∈ p.needs, i ∈ tSlots need.2
      · obtain ⟨need,member,used⟩ := source
        exact body.needs need member i used
      · exact False.elim (record_meet_slots _ i (fun need member used => source ⟨need,member,used⟩) input)
    · exact body.body i returned
  · intro need present i used
    obtain ⟨src,old,eq⟩ := outer_has_source present
    exact body.needs src old i (eq.symm ▸ used)
  · intro row present
    apply transfer_flow_row (p := p) (q := q) (fun _ h => h) (Nat.le_refl _) (Nat.le_refl _)
      ?_ (fun _ _ _ _ hit absent => False.elim (absent hit)) (body.forms row present)
    intro i _ priv
    refine ⟨?_,?_⟩
    · change i ∉ tSlots (Lexical.meet (Lexical.here p.needs)) ++ tSlots p.body
      rw [List.mem_append,not_or]
      exact ⟨record_meet_slots _ i priv.2,priv.1⟩
    · intro need present used
      obtain ⟨src,old,eq⟩ := outer_has_source present
      exact priv.2 src old (eq.symm ▸ used)

private theorem flow_join_window {n lo cut hi : Nat} {ctx extra : List (Fin n)}
    (p rest q : Lexical.Packet n)
    (past : Past ctx lo)
    (hp : Flow ctx lo cut p) (hr : Flow (ctx++extra) cut hi rest)
    (left : lo ≤ cut) (right : cut ≤ hi)
    (onlyExports : ∀ i ∈ extra, i ∈ tSlots p.body)
    (bodies : ∀ i ∈ tSlots q.body, i ∈ tSlots p.body ∨ i ∈ tSlots rest.body)
    (rows : q.bounds = p.bounds ++ rest.bounds)
    (needs : q.needs = p.needs ++ rest.needs) : Flow ctx lo hi q := by
  have toGlobalR (i : Fin n) (reachable : support (ctx++extra) cut hi i) :
      support ctx lo hi i := by
    rcases reachable with localWin | ref
    · exact .inl (win_mono localWin left (Nat.le_refl _))
    · rcases List.mem_append.mp ref with base | extra
      · exact .inr base
      · exact support_mono (hp.body i (onlyExports i extra)) (Nat.le_refl _) right
  have notImportR (i : Fin n) (range : win lo cut i) (prior : PrivateSlot p i) :
      i ∉ ctx++extra := by
    intro hit
    rcases List.mem_append.mp hit with base | extra
    · exact past_absent past i range.1 base
    · exact prior.1 (onlyExports i extra)
  have notImportL (i : Fin n) (range : win cut hi i) : i ∉ ctx :=
    past_absent past i (Nat.le_trans left range.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i seen
    rcases bodies i seen with l | r
    · exact support_mono (hp.body i l) (Nat.le_refl _) right
    · exact toGlobalR i (hr.body i r)
  · intro row found i seen
    rcases List.mem_append.mp (rows ▸ found) with l | r
    · exact support_mono (hp.bounds row l i seen) (Nat.le_refl _) right
    · exact toGlobalR i (hr.bounds row r i seen)
  · intro need found i seen
    rcases List.mem_append.mp (needs ▸ found) with l | r
    · exact support_mono (hp.needs need l i seen) (Nat.le_refl _) right
    · exact toGlobalR i (hr.needs need r i seen)
  · intro row found
    rcases List.mem_append.mp (rows ▸ found) with l | r
    · apply transfer_flow_row (p := p)
        (fun x h => rows ▸ List.mem_append_left _ h) (Nat.le_refl _) right ?_ ?_ (hp.forms _ l)
      · intro i key old
        refine ⟨?_,?_⟩
        · intro mem
          rcases bodies i mem with m₁ | m₂
          · exact old.1 m₁
          · exact absent_left key.2 hr.body (notImportR i key old) m₂
        · intro j present
          rcases List.mem_append.mp (needs ▸ present) with here | there
          · exact old.2 j here
          · exact absent_left key.2 (hr.needs j there) (notImportR i key old)
      · intro i key priv x present notOld
        rcases List.mem_append.mp (rows ▸ present) with here | there
        · exact False.elim (notOld here)
        · exact clean_local_input_of_absent _ _ (absent_left key.2 (hr.bounds x there) (notImportR i key priv))
    · apply transfer_flow_row (p := rest)
        (fun x h => rows ▸ List.mem_append_right _ h) left (Nat.le_refl _) ?_ ?_ (hr.forms _ r)
      · intro i key old
        refine ⟨?_,?_⟩
        · intro mem
          rcases bodies i mem with m₁ | m₂
          · exact absent_right key.1 hp.body (notImportL i key) m₁
          · exact old.1 m₂
        · intro j present
          rcases List.mem_append.mp (needs ▸ present) with here | there
          · exact absent_right key.1 (hp.needs j here) (notImportL i key)
          · exact old.2 j there
      · intro i key _ x present notOld
        rcases List.mem_append.mp (rows ▸ present) with here | there
        · exact clean_local_input_of_absent _ _ (absent_right key.1 (hp.bounds x here) (notImportL i key))
        · exact False.elim (notOld there)

private theorem flow_disjoint_concat {n lo cut hi : Nat} {ctx : List (Fin n)}
    (p rest q : Lexical.Packet n)
    (past : Past ctx lo) (hp : Flow ctx lo cut p) (hr : Flow ctx cut hi rest)
    (left : lo ≤ cut) (right : cut ≤ hi)
    (bodies : tSlots q.body = tSlots p.body ++ tSlots rest.body)
    (rows : q.bounds = p.bounds ++ rest.bounds)
    (needs : q.needs = p.needs ++ rest.needs) : Flow ctx lo hi q :=
  flow_join_window (extra := []) p rest q past hp (by simpa using hr) left right (by simp)
    (fun _ h => List.mem_append.mp (bodies ▸ h)) rows needs

private theorem flow_row_cons {n lo cut hi : Nat} {ctx : List (Fin n)} (label : Nat)
    (p : Lexical.Packet n) (rest : Lexical.RowPacket n)
    (past : Past ctx lo) (hp : Flow ctx lo cut p) (hr : Flow ctx cut hi rest.asValue)
    (left : lo ≤ cut) (right : cut ≤ hi) :
    Flow ctx lo hi (Lexical.rowCons label p rest).asValue :=
  flow_disjoint_concat p rest.asValue _ past hp hr left right rfl rfl rfl

private theorem projection_flow {n start hi : Nat} {ctx : List (Fin n)}
    (child : Lexical.Packet n) (out : Fin n) (label : Nat)
    (form : StructuralPortRow (.subtype child.body (.record (.cons label (.param out) .nil))))
    (hout : out.val = start) (room : start < hi) (hp : Flow ctx (start+1) hi child) :
    Flow ctx start hi (Lexical.projection label out child) := by
  let q := Lexical.projection label out child
  let row : Bound (Fin n) := .subtype child.body (.record (.cons label (.param out) .nil))
  have rows : q.bounds = row::child.bounds := rfl
  have slots : authoredRowSlots row = tSlots child.body ++ [out] := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i seen
    have same : i = out := by simpa [q,Lexical.projection,tSlots,ResidualComponents.variables] using seen
    subst i
    exact .inl ⟨by omega,by omega⟩
  · intro r seen i occurrence
    rcases List.mem_cons.mp (rows ▸ seen) with rfl | old
    · rw [slots,List.mem_append,List.mem_singleton] at occurrence
      rcases occurrence with already | rfl
      · exact support_mono (hp.body i already) (by omega) (Nat.le_refl _)
      · exact .inl ⟨by omega,by omega⟩
    · exact support_mono (hp.bounds r old i occurrence) (by omega) (Nat.le_refl _)
  · intro j hit i used
    exact support_mono (hp.needs j hit i used) (by omega) (Nat.le_refl _)
  · intro r seen
    rcases List.mem_cons.mp (rows ▸ seen) with rfl | old
    · exact .inl form
    · apply transfer_flow_row (p := child) (fun x h => rows ▸ List.mem_cons_of_mem _ h)
        (show start ≤ start+1 by omega) (Nat.le_refl _) ?_ ?_ (hp.forms _ old)
      · intro i key oldPrivate
        refine ⟨?_,oldPrivate.2⟩
        have ne : i ≠ out := by
          intro eq
          subst i
          have k := key.1
          omega
        simpa [q,Lexical.projection,tSlots,ResidualComponents.variables] using ne
      · intro i key oldPrivate x seenX noOld
        rcases List.mem_cons.mp (rows ▸ seenX) with rfl | present
        · apply clean_local_input_of_absent
          rw [slots,List.mem_append,List.mem_singleton,not_or]
          refine ⟨oldPrivate.1,?_⟩
          intro eq
          subst i
          have k := key.1
          omega
        · exact False.elim (noOld present)

private theorem call_flow {n start cut hi : Nat} {ctx : List (Fin n)}
    (fn arg : Lexical.Packet n) (i f out : Fin n)
    (shape : fn.body = .param f)
    (ini : i.val = start) (res : out.val = start+1)
    (left : start+2 ≤ cut) (right : cut≤hi) (past : Past ctx start)
    (hf : Flow ctx (start+2) cut fn) (ha : Flow ctx cut hi arg)
    (direct : Option (Lexical.Need n))
    (directScope : ∀ need, direct = some need →
      ∀ j ∈ tSlots need.2, j=i) :
    Flow ctx start hi (Lexical.call fn i out
      (match direct with | none => .accepts arg.body (.param i)::arg.bounds | some _ => arg.bounds)
      (direct.toList ++ arg.needs)) := by
  let q := Lexical.call fn i out
      (match direct with | none => .accepts arg.body (.param i)::arg.bounds | some _ => arg.bounds)
      (direct.toList ++ arg.needs)
  let p : Lexical.Packet n :=
    ⟨.record (.cons 0 fn.body (.cons 1 arg.body .nil)),fn.bounds ++ arg.bounds,fn.needs++arg.needs⟩
  have pastIn : Past ctx (start+2) := fun j used => Nat.lt_of_lt_of_le (past j used) (by omega)
  have h := flow_disjoint_concat fn arg p pastIn hf ha left right (by simp [p,tSlots,ResidualComponents.variables,
    ResidualComponents.rowVariables]) rfl rfl
  let callRow : Bound (Fin n) := .subtype (.param f) (.arrow (.param i) (.param out))
  let inRow : Bound (Fin n) := .accepts arg.body (.param i)
  have rows (r : Bound (Fin n)) : r ∈ q.bounds ↔
      r = callRow ∨ r ∈ p.bounds ∨ (direct=none ∧ r=inRow) := by
    cases direct <;> simp [q,p,callRow,inRow,Lexical.call,shape,List.mem_append] <;> grind
  have needs (need : Lexical.Need n) : need ∈ q.needs ↔
      need ∈ p.needs ∨ direct = some need := by
    cases direct <;> simp [q,p,Lexical.call,List.mem_append] <;> grind
  have fLive : f ∈ tSlots p.body := by
    simp [p,tSlots,ResidualComponents.variables,ResidualComponents.rowVariables,shape]
  have aLive (j : Fin n) (jSeen : j ∈ tSlots arg.body) : j ∈ tSlots p.body := by
    simpa only [p,tSlots,ResidualComponents.variables,ResidualComponents.rowVariables,
      List.append_nil,List.mem_append] using Or.inr jSeen
  have fScoped := h.body f fLive
  have iOut : i ≠ out := by intro eq; have same := congrArg Fin.val eq; omega
  have notImport : i ∉ ctx := past_absent past i (by omega)
  have fIn : f ≠ i := by
    intro eq
    subst f
    rcases fScoped with k | old
    · have enough := k.1
      omega
    · exact notImport old
  have outIn : out ≠ i := Ne.symm iOut
  have hide (j : Fin n) (winJ : win (start+2) hi j) : j≠i ∧ j≠out := by
    have k:=winJ.1
    constructor <;> intro eq <;> have same:=congrArg Fin.val eq <;> omega
  have callSlots : authoredRowSlots callRow = [f,i,out] := rfl
  have inSlots : authoredRowSlots inRow = tSlots arg.body ++ [i] := rfl
  have forwarded (j : Fin n) (inside : support ctx (start+2) hi j) :
      support ctx start hi j := support_mono inside (by omega) (Nat.le_refl _)
  have iOwned : win start hi i := ⟨by omega,by omega⟩
  have iScoped : support ctx start hi i := .inl iOwned
  have outScoped : support ctx start hi out := .inl ⟨by omega,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j mem
    change j ∈ tSlots (.param out) at mem
    have same : j=out := by simpa [tSlots,ResidualComponents.variables] using mem
    simpa only [same] using outScoped
  · intro b seen j mem
    rcases (rows b).mp seen with rfl | old | ⟨_,rfl⟩
    · rw [callSlots] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact forwarded _ fScoped
      · exact iScoped
      · exact outScoped
    · exact forwarded j (h.bounds b old j mem)
    · rw [inSlots,List.mem_append,List.mem_singleton] at mem
      rcases mem with occur | rfl
      · exact forwarded j (h.body j (aLive j occur))
      · exact iScoped
  · intro need seen j mem
    rcases (needs need).mp seen with old | root
    · exact forwarded j (h.needs need old j mem)
    · simpa only [directScope need root j mem] using iScoped
  · intro b seen
    rcases (rows b).mp seen with rfl | old | ⟨eval,rfl⟩
    · exact .inl (.basic (.call f i out))
    · apply transfer_flow_row (p := p)
        (fun x w => (rows x).mpr (.inr (.inl w))) (by omega) (Nat.le_refl _) ?_ ?_ (h.forms b old)
      · intro j inside priv
        refine ⟨?_,?_⟩
        · change j ∉ tSlots (.param out)
          simpa [tSlots,ResidualComponents.variables] using (hide j inside).2
        · intro need picked use
          rcases (needs need).mp picked with prior | added
          · exact priv.2 need prior use
          · exact (hide j inside).1 (directScope need added j use)
      · intro j inside priv x picked notOld
        apply clean_local_input_of_absent
        rcases (rows x).mp picked with rfl | prior | ⟨_,rfl⟩
        · rw [callSlots]
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨fun eq => priv.1 (eq.symm ▸ fLive),(hide j inside).1,(hide j inside).2⟩
        · exact False.elim (notOld prior)
        · rw [inSlots,List.mem_append,List.mem_singleton,not_or]
          exact ⟨fun occur => priv.1 (aLive _ occur),(hide j inside).1⟩
    · refine .inr ⟨i,f,out,arg.body,rfl,iOwned,(rows callRow).mpr (.inl rfl),?_,?_⟩
      · refine ⟨?_,?_⟩
        · change i ∉ tSlots (.param out)
          simpa [tSlots,ResidualComponents.variables] using iOut
        · intro need found
          rcases (needs need).mp found with old | impossible
          · exact absent_left (show i.val < start+2 by omega) (h.needs need old) notImport
          · rw [eval] at impossible
            contradiction
      · intro b found
        rcases (rows b).mp found with rfl | old | ⟨_,rfl⟩
        · exact clean_local_input_call i f out fIn outIn
        · exact clean_local_input_of_absent _ _
            (absent_left (show i.val < start+2 by omega) (h.bounds b old) notImport)
        · exact clean_local_input_accepts _ _ (fun used =>
            absent_left (show i.val < start+2 by omega) h.body notImport (aLive _ used))

/-- True if the tail is computed or is a read of one of the nearest
monomorphic let slots. Such a term may safely occur as an evaluated
argument without pushing a demand through an opaque let boundary. -/
def producedTail (owned : Nat) : Expr → Bool
  | .var i => decide (i<owned)
  | .field e _ => producedTail owned e
  | .letE _ e => producedTail (owned+1) e
  | _ => true
termination_by structural e => e

private theorem produced_tail_go (e : Expr) (owned : Nat) (flags : List Bool)
    (h : producedTail owned e = true) :
    MixedMono.tailInput (List.replicate owned false ++ flags) e = false := by
  cases e <;> try rfl
  case var i =>
    have within : i < owned := of_decide_eq_true h
    have inPrefix : i < (List.replicate owned false).length := by simpa using within
    rw [MixedMono.tailInput,List.getElem?_append_left inPrefix]
    simp [within]
  case field child label =>
    apply produced_tail_go child owned flags h
  case letE rhs body =>
    have scope := produced_tail_go body (owned+1) flags h
    simpa [List.replicate_succ,MixedMono.tailInput] using scope
termination_by structural e

/-- The source constructors whose emitted producer is a port. A
computed monomorphic let has the kind of its continuation. -/
def wireSource : Expr → Bool
  | .var _ | .app _ _ | .field _ _ => true
  | .letE _ body => wireSource body
  | .caseE _ [(.wildcard,body)] | .caseE _ [(.bind,body)] => wireSource body
  | _ => false
termination_by structural e => e

/-- Look only at the first visible written field, matching record lookup
in the declarative and executable models, including duplicate labels. -/
def visibleWireField (label : Nat) : List (Nat × Expr) → Bool
  | [] => false
  | (k,e)::tail => if k=label then wireSource e else visibleWireField label tail

mutual
/-- Direct value-to-port source trees and their record fields. The index
marks expressions whose emitted producer is a parameter (rather than a
written structure). It is a source grammar, not an inference path. -/
  inductive AllocatedPortTree : Nat → Bool → Expr → Prop
    | input {depth : Nat} (i : Nat) (bound : i < depth) : AllocatedPortTree depth true (.var i)
    | literal {depth : Nat} (l : Literal) : AllocatedPortTree depth false (.lit l)
    | projection {depth : Nat} {e : Expr} (term : AllocatedPortTree depth true e) (label : Nat) :
        AllocatedPortTree depth true (.field e label)
    | writtenProjection {depth : Nat} {fields : List (Nat × Expr)} (many : AllocatedPortFields depth fields)
        (label : Nat) (present : visibleWireField label fields = true) :
        AllocatedPortTree depth true (.field (.record fields) label)
    | application {depth : Nat} {f a : Expr} {port : Bool}
        (fn : AllocatedPortTree depth true f) (arg : AllocatedPortTree depth port a) :
        AllocatedPortTree depth true (.app f a)
    | record {depth : Nat} {fields : List (Nat × Expr)} (closed : AllocatedPortFields depth fields) :
        AllocatedPortTree depth false (.record fields)
    | abstraction {depth : Nat} {e : Expr} {port : Bool}
        (body : AllocatedPortTree (depth+1) port e) : AllocatedPortTree depth false (.lam e)
    | letMono {depth : Nat} {rhs body : Expr} {port : Bool}
        (binding : AllocatedPortTree depth true rhs) (computed : rhs.isValue = false)
        (tail : AllocatedPortTree (depth+1) port body) (safe : producedTail 1 body = true) :
        AllocatedPortTree depth port (.letE rhs body)
    | wildcard {depth : Nat} {src body : Expr} {p q : Bool}
        (source : AllocatedPortTree depth p src) (branch : AllocatedPortTree depth q body) :
        AllocatedPortTree depth q (.caseE src [(.wildcard,body)])
    | bindCase {depth : Nat} {src body : Expr} {p : Bool}
        (source : AllocatedPortTree depth true src) (branch : AllocatedPortTree (depth+1) p body) :
        AllocatedPortTree depth p (.caseE src [(.bind,body)])
    | defaultCase {depth : Nat} {src : Expr} {a b : Pattern × Expr} {tail : List (Pattern × Expr)}
        (source : AllocatedPortTree depth true src)
        (branches : AllocatedDefaultArms depth (a::b::tail)) :
        AllocatedPortTree depth false (.caseE src (a::b::tail))

  inductive AllocatedPortFields : Nat → List (Nat × Expr) → Prop
    | nil {depth : Nat} : AllocatedPortFields depth []
    | cons {depth : Nat} {e : Expr} {es : List (Nat × Expr)} {port : Bool} (label : Nat)
        (head : AllocatedPortTree depth port e) (tail : AllocatedPortFields depth es) :
        AllocatedPortFields depth ((label,e)::es)

  inductive AllocatedDefaultArms : Nat → List (Pattern × Expr) → Prop
    | nil {depth : Nat} : AllocatedDefaultArms depth []
    | wildcard {depth : Nat} {body : Expr} {rest : List (Pattern × Expr)} {port : Bool}
        (one : AllocatedPortTree depth port body) (more : AllocatedDefaultArms depth rest) :
        AllocatedDefaultArms depth ((.wildcard,body)::rest)
    | bind {depth : Nat} {body : Expr} {rest : List (Pattern × Expr)} {port : Bool}
        (one : AllocatedPortTree (depth+1) port body) (more : AllocatedDefaultArms depth rest) :
        AllocatedDefaultArms depth ((.bind,body)::rest)
end

private theorem allocated_default_no_family {d : Nat} {arms : List (Pattern × Expr)}
    (source : AllocatedDefaultArms d arms) : MixedMono.firstFamily arms = none := by
  induction arms with
  | nil => rfl
  | cons first rest ih =>
    cases source with
    | wildcard one tail => exact ih tail
    | bind one tail => exact ih tail

private theorem allocation_not_tail_or_direct {d : Nat} {e : Expr} {isPort : Bool}
    (form : AllocatedPortTree d isPort e) (flags : List Bool) :
    MixedMono.directInput flags e = true ∨ MixedMono.tailInput flags e = false := by
  refine AllocatedPortTree.rec
    (motive_1 := fun _ _ a _ => MixedMono.directInput flags a = true ∨ MixedMono.tailInput flags a = false)
    (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by intros; exact .inr rfl) (by intros; exact .inr rfl) (by intros; exact .inr rfl)
    (by intros; trivial) ?_ (by intros; trivial) (by intros; trivial) (by intros; trivial) form
  · intro _ i _
    cases h : flags[i]?.getD false <;>
      simp [MixedMono.directInput,MixedMono.tailInput,FieldDemand.root,h]
  · intros
    exact .inr rfl
  · intro _ e term label ih
    simpa only [MixedMono.directInput,MixedMono.tailInput,FieldDemand.root] using ih
  · intros
    exact .inr rfl
  · intros
    exact .inr rfl
  · intros
    exact .inr rfl
  · intros
    exact .inr rfl
  · intro depth rhs body port head computed tail safe prior next
    exact .inr (by simpa [MixedMono.tailInput] using produced_tail_go body 1 flags safe)
  · intros
    trivial

private theorem allocated_port_plain {d : Nat} {e : Expr} {isPort : Bool}
    (form : AllocatedPortTree d isPort e) (env : Env) (flags : List Bool)
    (count : flags.length = d) : MixedMono.Plain env flags e := by
  refine AllocatedPortTree.rec
    (motive_1 := fun depth _ a _ => ∀ flags : List Bool, flags.length = depth → MixedMono.Plain env flags a)
    (motive_2 := fun depth fields _ => ∀ flags : List Bool, flags.length = depth →
      MixedMono.PlainRows env flags fields)
    (motive_3 := fun depth arms _ => ∀ flags : List Bool, flags.length = depth →
      MixedMono.PlainArms env flags none arms) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by intros; trivial) ?_ (by intros; trivial) ?_ ?_ form flags count
  · intro _ i h flags count
    exact (show i<flags.length+env.locals.length by omega)
  · intros
    trivial
  · intro _ _ _ _ ih flags count
    exact ih flags count
  · intro _ _ _ _ _ ih flags count
    exact ih flags count
  · intro _ f a port fn arg hf ha flags count
    obtain direct | ordinary := allocation_not_tail_or_direct arg flags
    · exact ⟨hf flags count,.inl direct⟩
    · exact ⟨hf flags count,.inr ⟨ordinary,ha flags count⟩⟩
  · intro _ _ _ ih flags count
    exact ih flags count
  · intro depth e port child ih flags count
    exact ih (true::flags) (by simp [count])
  · intro depth rhs body port binding computed tail safe ihB ihT flags count
    exact ⟨computed,ihB flags count,ihT (false::flags) (by simp [count])⟩
  · intro _ _ _ _ _ _ _ src branch flags count
    exact ⟨src flags count,branch flags count⟩
  · intro _ _ _ _ _ _ src branch flags count
    exact ⟨src flags count,branch (false::flags) (by simp [count])⟩
  · intro _ src a b tail _ arms hs ha flags count
    have same : MixedMono.Plain env flags (.caseE src (a::b::tail)) =
        (MixedMono.Plain env flags src ∧ ∃ mode, MixedMono.caseHead env (a::b::tail) = some mode ∧
          MixedMono.PlainArms env flags mode (a::b::tail)) := by
      obtain ⟨p,e⟩ := a
      cases p <;> rfl
    rw [same]
    refine ⟨hs flags count,none,?_ ,ha flags count⟩
    simp [MixedMono.caseHead,allocated_default_no_family arms]
  · intro _ _ _ _ _ _ _ hf ht flags count
    exact ⟨hf flags count,ht flags count⟩
  · intro _ _ _ _ _ _ hbody hrest flags count
    exact ⟨[],rfl,hbody flags count,hrest flags count⟩
  · intro _ _ _ _ _ _ hbody hrest flags count
    exact ⟨[none],rfl,hbody (false::flags) (by simp [count]),hrest flags count⟩

private theorem allocated_port_kind {d : Nat} {e : Expr} {isPort : Bool}
    (form : AllocatedPortTree d isPort e) : wireSource e = isPort := by
  refine AllocatedPortTree.rec
    (motive_1 := fun _ port e _ => wireSource e = port)
    (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ form
  all_goals try (intros; rfl)
  all_goals try (intros; exact True.intro)
  · intro depth rhs body port bind comp tail safe ih1 ih2
    exact ih2
  · intro _ _ _ _ _ _ _ _ ih
    exact ih
  · intro _ _ _ _ _ _ _ ih
    exact ih
  · intro _ _ a b tail _ _ _ _
    obtain ⟨p,e⟩ := a
    cases p <;> rfl

private def ScopedFrames {n : Nat} (imports : List (Fin n)) (frames : List (MixedMono.Frame n)) : Prop :=
  ∀ frame ∈ frames, (∃ j, frame = .input j) ∨ (∃ i ∈ imports, frame = .mono (.param i))

private def ScopedTreePacket {n : Nat} (imports : List (Fin n)) (start last : Nat) (isPort : Bool)
    (p : Lexical.Packet n) : Prop :=
  Flow imports start last p ∧ (isPort = true → ∃ i, p.body = .param i)

/-- A computed binder exports only its symbolic result to the next window;
the same flow argument serves a nonrecursive let and a default binder arm. -/
private theorem flow_join_mono_body {n : Nat}
    (env : Env) (bank depth : Nat) (frames : List (MixedMono.Frame n))
    (count : frames.length = depth) (imports : List (Fin n)) (inputs : ScopedFrames imports frames)
    (start cut : Nat) (past : Past imports start) (firstOrder : start ≤ cut)
    (value : Lexical.Packet n) (provided : ScopedTreePacket imports start cut true value)
    (body : Expr) (port : Bool) (p : Lexical.Packet n)
    (byTail : ∀ (imports : List (Fin n)) (frames : List (MixedMono.Frame n)),
      frames.length = depth+1 → ScopedFrames imports frames → ∀ next, Past imports next →
        ∀ q, MixedMono.emit env bank frames next body = some q →
        ScopedTreePacket imports next (next+MixedMono.width bank body) port q)
    (built : (MixedMono.emit env bank (.mono value.body::frames) cut body).map
        (MixedMono.joinLet value) = some p) :
    ScopedTreePacket imports start (cut+MixedMono.width bank body) port p := by
  obtain ⟨bindingFlow,head⟩ := provided
  obtain ⟨i,bodyPort⟩ := head rfl
  have exported : i ∈ tSlots value.body := by simp [bodyPort,tSlots,ResidualComponents.variables]
  let later : List (MixedMono.Frame n) := .mono value.body::frames
  have countNext : later.length = depth+1 := by simp [later,count]
  have visible : ScopedFrames (imports++[i]) later := by
    intro item picked
    rcases List.mem_cons.mp picked with atHead | inTail
    · exact .inr ⟨i,List.mem_append_right _ (by simp),
        atHead.trans (congrArg MixedMono.Frame.mono bodyPort)⟩
    · rcases inputs item inTail with left | ⟨j,old,slot⟩
      · exact .inl left
      · exact .inr ⟨j,List.mem_append_left _ old,slot⟩
  have pastNext : Past (imports++[i]) cut := by
    intro j present
    rcases List.mem_append.mp present with older | inbound
    · exact Nat.lt_of_lt_of_le (past j older) firstOrder
    · have same := List.mem_singleton.mp inbound
      subst j
      exact support_in_shift (bindingFlow.body i exported) past firstOrder
  change (MixedMono.emit env bank later cut body).map _ = some p at built
  cases future : MixedMono.emit env bank later cut body with
  | none => simp [future] at built
  | some next =>
    simp only [future,Option.map_some,Option.some.injEq] at built
    subst p
    obtain ⟨nextFlow,result⟩ := byTail (imports++[i]) later countNext visible _ pastNext _ future
    exact ⟨flow_join_window value next _ past bindingFlow nextFlow firstOrder (by omega)
      (fun j h => by simpa only [List.mem_singleton.mp h] using exported)
      (fun _ h => .inr h) rfl rfl,result⟩

private theorem allocated_tree_flow {n d : Nat} {e : Expr} {isPort : Bool}
    (form : AllocatedPortTree d isPort e) (env : Env) (bank : Nat)
    (frames : List (MixedMono.Frame n)) (count : frames.length = d)
    (imports : List (Fin n)) (inputs : ScopedFrames imports frames)
    (start : Nat) (past : Past imports start) (p : Lexical.Packet n)
    (built : MixedMono.emit env bank frames start e = some p) :
    ScopedTreePacket imports start (start+MixedMono.width bank e) isPort p := by
  refine AllocatedPortTree.rec
    (motive_1 := fun depth port e _ =>
      ∀ (imports : List (Fin n)) (frames : List (MixedMono.Frame n)), frames.length = depth →
        ScopedFrames imports frames → ∀ start, Past imports start →
          ∀ p, MixedMono.emit env bank frames start e = some p →
            ScopedTreePacket imports start (start+MixedMono.width bank e) port p)
    (motive_2 := fun depth fields _ =>
      ∀ (imports : List (Fin n)) (frames : List (MixedMono.Frame n)), frames.length = depth →
        ScopedFrames imports frames → ∀ start, Past imports start →
          ∀ p, MixedMono.emitRows env bank frames start fields = some p →
            Flow imports start (start+MixedMono.widths bank fields) p.asValue ∧
              ∀ label, visibleWireField label fields = true →
                ∃ i, SharedRecordCertificate.readField p.shape label = some (.param i))
    (motive_3 := fun depth arms _ =>
      ∀ (imports : List (Fin n)) (frames : List (MixedMono.Frame n)), frames.length = depth →
        ScopedFrames imports frames → ∀ i ∈ imports, ∀ start, Past imports start →
          ∀ p, MixedMono.emitArms env bank frames none (.param i) start arms = some p →
            Flow imports start (start+MixedMono.armWidths bank arms) p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    form imports frames count inputs start past p built
  · intro depth v hv imports frames count inputs start past p built
    have idx : v < frames.length := by omega
    rw [MixedMono.emit,List.getElem?_eq_getElem idx] at built
    rcases inputs frames[v] (List.getElem_mem idx) with ⟨j,pick⟩ | ⟨old,used,pick⟩
    · rw [pick] at built
      by_cases room : start < n
      · simp only [dite_eq_left room,Option.some.injEq] at built
        subst p
        let i : Fin n := ⟨start,room⟩
        have h : support imports start (start+MixedMono.width bank (.var v)) i := by
          apply Or.inl
          have one := Nat.le_max_left 1 bank
          simp only [win,i,MixedMono.width]
          omega
        refine ⟨slot_flow imports _ _ i h [(j,.param i)] ?_,fun _ => ⟨i,rfl⟩⟩
        intro need present k seen
        have same := List.mem_singleton.mp present
        subst need
        simp only [tSlots,ResidualComponents.variables,List.mem_singleton] at seen
        subst k
        exact h
      · simp [room] at built
    · rw [pick] at built
      cases built
      exact ⟨slot_flow imports _ _ old (.inr used) [] (by simp),fun _ => ⟨old,rfl⟩⟩
  · intro depth l imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    cases built
    refine ⟨⟨?_,by simp,by simp,by simp⟩,by simp⟩
    intro i seen
    cases l <;> simp [Intro.literalBody,tSlots,ResidualComponents.variables] at seen
  · intro depth child term label byTerm imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    by_cases room : start < n
    · rw [dite_eq_left room] at built
      cases read : MixedMono.emit env bank frames (start+1) child with
      | none => simp [read] at built
      | some q =>
        simp only [read,Option.map_some,Option.some.injEq] at built
        subst p
        obtain ⟨inWindow,wire⟩ := byTerm imports frames count inputs _ (fun j used => Nat.lt_of_lt_of_le (past j used) (by omega)) _ read
        obtain ⟨src,form⟩ := wire rfl
        refine ⟨?_,fun _ => ⟨⟨start,room⟩,rfl⟩⟩
        have upper : start + MixedMono.width bank (.field child label) =
            (start+1)+MixedMono.width bank child := by simp [MixedMono.width,Nat.add_assoc]
        rw [upper]
        apply projection_flow (start := start) q ⟨start,room⟩ label ?_ rfl (by omega) inWindow
        rw [form]
        exact .basic (.field src _ label)
    · simp [room] at built
  · intro depth fields many label present byRows imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    by_cases room : start < n
    · rw [dite_eq_left room] at built
      have call : MixedMono.emit env bank frames (start+1) (.record fields) =
          (MixedMono.emitRows env bank frames (start+1) fields).map Lexical.RowPacket.asValue := rfl
      rw [call] at built
      cases read : MixedMono.emitRows env bank frames (start+1) fields with
      | none => simp [read] at built
      | some q =>
        simp only [read,Option.map_some,Option.some.injEq] at built
        subst p
        obtain ⟨allocated,selected⟩ := byRows imports frames count inputs _
          (fun j used => Nat.lt_of_lt_of_le (past j used) (by omega)) _ read
        obtain ⟨src,visible⟩ := selected label present
        refine ⟨?_,fun _ => ⟨⟨start,room⟩,rfl⟩⟩
        have upper : start + MixedMono.width bank (.field (.record fields) label) =
            (start+1)+MixedMono.widths bank fields := by simp [MixedMono.width,Nat.add_assoc]
        rw [upper]
        exact projection_flow (start := start) q.asValue ⟨start,room⟩ label
          (.recordField q.shape label src _ visible) rfl (by omega) allocated
    · simp [room] at built
  · intro depth f a port fterm aterm byFn byArg imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    by_cases room : start+1 < n
    · rw [dite_eq_left room] at built
      let i : Fin n := ⟨start,by omega⟩
      let out : Fin n := ⟨start+1,room⟩
      let cut := start+2+MixedMono.width bank f
      let hi := cut+MixedMono.width bank a
      have endEq : start+MixedMono.width bank (.app f a) = hi := by
        simp [MixedMono.width,hi,cut,Nat.add_assoc]
      have lowCut : start+2≤cut := by dsimp [cut]; omega
      have cutHigh : cut≤hi := by dsimp [hi]; omega
      cases readFn : MixedMono.emit env bank frames (start+2) f with
      | none => simp [readFn] at built
      | some fn =>
        rw [readFn] at built
        obtain ⟨hf,wire⟩ := byFn imports frames count inputs _ (fun j used => Nat.lt_of_lt_of_le (past j used) (by omega)) _ readFn
        obtain ⟨fSlot,head⟩ := wire rfl
        cases demand : MixedMono.demandRoot frames a with
        | none =>
          by_cases blocked : MixedMono.tailInput (List.map MixedMono.Frame.isInput frames) a = true
          · simp [demand,blocked] at built
          · simp only [demand,ite_eq_right blocked] at built
            change (MixedMono.emit env bank frames cut a).map _ = some p at built
            cases readArg : MixedMono.emit env bank frames cut a with
            | none => simp [readArg] at built
            | some arg =>
              simp only [readArg,Option.map_some,Option.some.injEq] at built
              subst p
              obtain ⟨ha,_⟩ := byArg imports frames count inputs _ (fun j used => Nat.lt_of_lt_of_le (past j used) (by omega)) _ readArg
              rw [endEq]
              exact ⟨call_flow fn arg i fSlot out head rfl rfl lowCut cutHigh past hf ha none (by simp),
                fun _ => ⟨out,rfl⟩⟩
        | some demandPair =>
          obtain ⟨readIndex,j⟩ := demandPair
          simp only [demand,Option.some.injEq] at built
          subst p
          let arg : Lexical.Packet n := ⟨.never,[],[]⟩
          have ha : Flow imports cut hi arg := by constructor <;> simp [arg,tSlots,ResidualComponents.variables]
          rw [endEq]
          refine ⟨call_flow fn arg i fSlot out head rfl rfl lowCut cutHigh past hf ha
            (some (j,FieldDemand.pull a (.param i))) ?_,fun _ => ⟨out,rfl⟩⟩
          intro need same k use
          cases same
          simpa [field_pull_slots,tSlots,ResidualComponents.variables] using use
    · simp [room] at built
  · intro depth fields many byRows imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    cases read : MixedMono.emitRows env bank frames start fields with
    | none => simp [read] at built
    | some rows =>
      simp only [read,Option.map_some,Option.some.injEq] at built
      subst p
      exact ⟨(byRows imports frames count inputs _ past _ read).1,by simp⟩
  · intro depth child port term byTerm imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    let entered : List (MixedMono.Frame n) := MixedMono.pushInput frames
    have countNext : entered.length = depth+1 := by simp [entered,MixedMono.pushInput,count]
    have visible : ScopedFrames imports entered := by
      intro item picked
      rcases List.mem_cons.mp picked with atHead | inTail
      · exact .inl ⟨0,atHead⟩
      · obtain ⟨before,old,rfl⟩ := List.mem_map.mp inTail
        rcases inputs before old with ⟨k,rfl⟩ | ⟨i,hit,rfl⟩
        · exact .inl ⟨k+1,rfl⟩
        · exact .inr ⟨i,hit,rfl⟩
    change (MixedMono.emit env bank entered start child).map _ = some p at built
    cases after : MixedMono.emit env bank entered start child with
    | none => simp [after] at built
    | some q =>
      simp only [after,Option.map_some,Option.some.injEq] at built
      subst p
      obtain ⟨body,_⟩ := byTerm imports entered countNext visible _ past _ after
      exact ⟨abstract_flow q body,by simp⟩
  · intro depth rhs body port binding computed tail safe byBinding byTail imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    simp only [computed,Bool.false_eq_true,ite_false] at built
    cases first : MixedMono.emit env bank frames start rhs with
    | none => simp [first] at built
    | some value =>
      rw [first] at built
      have flow := flow_join_mono_body env bank depth frames count imports inputs start _
        past (by omega) value (byBinding imports frames count inputs _ past _ first) body port p byTail built
      simpa only [MixedMono.width,Nat.add_assoc] using flow
  · intro depth src body pSrc pBody authSrc authBody bySrc byBody imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    cases first : MixedMono.emit env bank frames start src with
    | none => simp [first] at built
    | some value =>
      rw [first] at built
      let cut := start+MixedMono.width bank src
      have ord : start ≤ cut := by dsimp [cut]; omega
      let later := cut+MixedMono.width bank body
      have a := (bySrc imports frames count inputs start past value first).1
      have pastNext : Past imports cut := fun i seen => Nat.lt_of_lt_of_le (past i seen) ord
      change (MixedMono.emit env bank frames cut body).map _ = some p at built
      cases future : MixedMono.emit env bank frames cut body with
      | none => simp [future] at built
      | some next =>
        simp only [future,Option.map_some,Option.some.injEq] at built
        subst p
        obtain ⟨flow,wire⟩ := byBody imports frames count inputs cut pastNext _ future
        have joint : Flow imports start later (MixedMono.joinLet value next) :=
          flow_join_window (extra := []) value next _ past a (by simpa using flow) ord (by dsimp [later]; omega)
            (by simp) (fun _ h => .inr h) rfl rfl
        refine ⟨?_,wire⟩
        simpa only [later,cut,MixedMono.width,MixedMono.armWidths,Nat.add_zero,Nat.add_assoc] using joint
  · intro depth src body port authSrc authBody bySrc byBody imports frames count inputs start past p built
    rw [MixedMono.emit] at built
    cases first : MixedMono.emit env bank frames start src with
    | none => simp [first] at built
    | some value =>
      rw [first] at built
      have flow := flow_join_mono_body env bank depth frames count imports inputs start _
        past (by omega) value (bySrc imports frames count inputs _ past _ first) body port p byBody built
      simpa only [MixedMono.width,MixedMono.armWidths,Nat.add_zero,Nat.add_assoc] using flow
  · intro depth src head middle tail _ arms bySrc byArms imports frames count inputs start past p built
    rw [MixedMono.emit] at built <;> try (intro b h; cases h)
    have headRead : MixedMono.caseHead env (head::middle::tail) = some none := by
      simp [MixedMono.caseHead,allocated_default_no_family arms]
    rw [headRead] at built
    cases first : MixedMono.emit env bank frames start src with
    | none => simp [first] at built
    | some value =>
      rw [first] at built
      let cut := start+MixedMono.width bank src
      let hi := cut+MixedMono.armWidths bank (head::middle::tail)
      have firstOrder : start ≤ cut := by dsimp [cut]; omega
      have secondOrder : cut ≤ hi := by dsimp [hi]; omega
      obtain ⟨flow,port⟩ := bySrc imports frames count inputs _ past _ first
      obtain ⟨i,bodyPort⟩ := port rfl
      have exported : i ∈ tSlots value.body := by simp [bodyPort,tSlots,ResidualComponents.variables]
      have visible : ScopedFrames (imports++[i]) frames := by
        intro frame mem
        rcases inputs frame mem with l | ⟨j,hj,same⟩
        · exact .inl l
        · exact .inr ⟨j,List.mem_append_left _ hj,same⟩
      have nextPast : Past (imports++[i]) cut := by
        intro j seen
        rcases List.mem_append.mp seen with prior | fresh
        · exact Nat.lt_of_lt_of_le (past j prior) firstOrder
        · have same := List.mem_singleton.mp fresh
          subst j
          exact support_in_shift (flow.body i exported) past firstOrder
      change (do
        let arms ← MixedMono.emitArms env bank frames none value.body cut (head::middle::tail)
        some (MixedMono.casePacket none value arms)) = some p at built
      rw [bodyPort] at built
      cases next : MixedMono.emitArms env bank frames none (.param i) cut (head::middle::tail) with
      | none => simp [next] at built
      | some q =>
        rw [next] at built
        have eq : some (MixedMono.casePacket none value q) = some p := built
        have read := Option.some.inj eq
        subst p
        have af := byArms (imports++[i]) frames count visible i (by simp) cut nextPast q next
        have joint : Flow imports start hi (MixedMono.joinLet value q) :=
          flow_join_window value q _ past flow af firstOrder secondOrder
            (fun j h => by simpa only [List.mem_singleton.mp h] using exported)
            (fun _ h => .inr h) rfl rfl
        exact ⟨by simpa only [hi,cut,MixedMono.width,Nat.add_assoc,MixedMono.casePacket] using joint,by simp⟩
  · intro depth imports frames count inputs start past p built
    rw [MixedMono.emitRows] at built
    cases built
    refine ⟨?_,by simp [visibleWireField]⟩
    constructor <;> simp [Lexical.rowNil,Lexical.RowPacket.asValue,tSlots,
      ResidualComponents.variables,ResidualComponents.rowVariables]
  · intro depth e es port label head tail byHead byTail imports frames count inputs start past p built
    rw [MixedMono.emitRows] at built
    cases first : MixedMono.emit env bank frames start e with
    | none => simp [first] at built
    | some value =>
      rw [first] at built
      let split := start+MixedMono.width bank e
      cases next : MixedMono.emitRows env bank frames split es with
      | none =>
        change (MixedMono.emitRows env bank frames split es).map _ = some p at built
        simp [next] at built
      | some rest =>
        change (MixedMono.emitRows env bank frames split es).map _ = some p at built
        simp only [next,Option.map_some,Option.some.injEq] at built
        subst p
        obtain ⟨fv,wire⟩ := byHead imports frames count inputs _ past _ first
        obtain ⟨fr,selected⟩ := byTail imports frames count inputs _
          (fun j used => Nat.lt_of_lt_of_le (past j used) (by dsimp [split]; omega)) _ next
        have joined := flow_row_cons label value rest past fv fr
          (show start≤split by dsimp [split]; omega)
          (show split≤split+MixedMono.widths bank es by omega)
        refine ⟨by simpa only [split,MixedMono.widths,Nat.add_assoc] using joined,?_⟩
        intro queried found
        by_cases firstMatch : label=queried
        · subst queried
          have sourceTag : wireSource e = true := by simpa [visibleWireField] using found
          have portIs : port = true := (allocated_port_kind head).symm.trans sourceTag
          obtain ⟨i,readBody⟩ := wire portIs
          exact ⟨i,by simp [Lexical.rowCons,SharedRecordCertificate.readField,readBody]⟩
        · have later : visibleWireField queried es = true := by
            simpa [visibleWireField,firstMatch] using found
          obtain ⟨i,readBody⟩ := selected queried later
          exact ⟨i,by simp [Lexical.rowCons,SharedRecordCertificate.readField,firstMatch,readBody]⟩

  · intro depth imports frames count inputs i owned start past p built
    rw [MixedMono.emitArms] at built
    cases built
    constructor <;> simp [tSlots,ResidualComponents.variables]
  · intro depth body rest port _ _ left right imports frames count inputs i owned start past p built
    rw [MixedMono.emitArms] at built
    simp only [MixedMono.armCodes,MixedMono.codeFrames] at built
    let cut := start+MixedMono.width bank body
    have order : start ≤ cut := by dsimp [cut]; omega
    have nextPast : Past imports cut := fun j used => Nat.lt_of_lt_of_le (past j used) order
    change (do
      let head ← MixedMono.emit env bank frames start body
      let tail ← MixedMono.emitArms env bank frames none (.param i) cut rest
      some (MixedMono.unionArms head tail)) = some p at built
    cases first : MixedMono.emit env bank frames start body with
    | none => rw [first] at built; contradiction
    | some head =>
      rw [first] at built
      cases next : MixedMono.emitArms env bank frames none (.param i) cut rest with
      | none => rw [next] at built; contradiction
      | some tail =>
        rw [next] at built
        have eq : some (MixedMono.unionArms head tail) = some p := built
        have read := Option.some.inj eq
        subst p
        have hf := (left imports frames count inputs _ past _ first).1
        have ht := right imports frames count inputs i owned _ nextPast _ next
        have joint := flow_disjoint_concat head tail (MixedMono.unionArms head tail) past hf ht
          order (by dsimp [cut]; omega) rfl rfl rfl
        simpa only [cut,MixedMono.armWidths,Nat.add_assoc] using joint
  · intro depth body rest port _ _ left right imports frames count inputs i owned start past p built
    rw [MixedMono.emitArms] at built
    simp only [MixedMono.armCodes,MixedMono.codeFrames] at built
    let cut := start+MixedMono.width bank body
    let incoming : List (MixedMono.Frame n) := .mono (.param i)::frames
    have countNew : incoming.length = depth+1 := by simp [incoming,count]
    have inputsNew : ScopedFrames imports incoming := by
      intro frame seen
      rcases List.mem_cons.mp seen with rfl | old
      · exact .inr ⟨i,owned,rfl⟩
      · exact inputs frame old
    have order : start ≤ cut := by dsimp [cut]; omega
    have nextPast : Past imports cut := fun j used => Nat.lt_of_lt_of_le (past j used) order
    change (do
      let head ← MixedMono.emit env bank incoming start body
      let tail ← MixedMono.emitArms env bank frames none (.param i) cut rest
      some (MixedMono.unionArms head tail)) = some p at built
    cases first : MixedMono.emit env bank incoming start body with
    | none => rw [first] at built; contradiction
    | some head =>
      rw [first] at built
      cases next : MixedMono.emitArms env bank frames none (.param i) cut rest with
      | none => rw [next] at built; contradiction
      | some tail =>
        rw [next] at built
        have eq : some (MixedMono.unionArms head tail) = some p := built
        have read := Option.some.inj eq
        subst p
        have hf := (left imports incoming countNew inputsNew _ past _ first).1
        have ht := right imports frames count inputs i owned _ nextPast _ next
        have joint := flow_disjoint_concat head tail (MixedMono.unionArms head tail) past hf ht
          order (by dsimp [cut]; omega) rfl rfl rfl
        simpa only [cut,MixedMono.armWidths,Nat.add_assoc] using joint

private theorem allocated_flow_admitted {n start last : Nat} {imports : List (Fin n)}
    {p : Lexical.Packet n} (flow : Flow imports start last p) :
    AdmittedWrittenLanguage ⟨n,p.bounds,p.body⟩ := by
  let s : Scheme := ⟨n,p.bounds,p.body⟩
  apply Or.inl
  apply Or.inl
  apply structural_ports_with_isolated_ingress_admitted s
  intro b seen
  rcases flow.forms b seen with form | ⟨i,f,out,v,rfl,_,pair,priv,clean⟩
  · exact .inl form
  · exact .inr (isolated_ingress_of_clean_rows s i f out v priv.1 seen pair clean)

private theorem allocated_port_lambda_admitted (env : Env) {body : Expr} {isPort : Bool}
    (source : AllocatedPortTree 1 isPort body)
    (p : Lexical.Packet (MixedMono.bodyWidth env (.lam body)))
    (built : MixedMono.emit env (MixedMono.bank env (.lam body)) [] 0 (.lam body) = some p) :
    AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam body),p.bounds,p.body⟩ := by
  let width := MixedMono.bodyWidth env (.lam body)
  let bank := MixedMono.bank env (.lam body)
  let frames : List (MixedMono.Frame width) := [.input 0]
  rw [MixedMono.emit] at built
  change (MixedMono.emit env bank frames 0 body).map _ = some p at built
  cases written : MixedMono.emit env bank frames 0 body with
  | none => simp [written] at built
  | some q =>
    simp only [written,Option.map_some,Option.some.injEq] at built
    subst p
    have inputs : ScopedFrames [] frames := by
      intro f found
      have he : f = .input 0 := List.mem_singleton.mp found
      exact .inl ⟨0,he⟩
    obtain ⟨flow,_⟩ := allocated_tree_flow source env bank frames rfl [] inputs 0 (by simp [Past]) q written
    exact allocated_flow_admitted (abstract_flow q flow)




/- Record expressions whose only producers are the enclosing binder,
literals and record constructors. The index tracks occurrence of the
binder, rather than depth or width. -/
mutual
  inductive OpenDataTree : Bool → Expr → Prop
    | input : OpenDataTree true (.var 0)
    | literal (l : Literal) : OpenDataTree false (.lit l)
    | record {uses : Bool} {fields : List (Nat × Expr)}
        (child : OpenDataRows uses fields) : OpenDataTree uses (.record fields)

  inductive OpenDataRows : Bool → List (Nat × Expr) → Prop
    | nil : OpenDataRows false []
    | cons {h t : Bool} {e : Expr} {es : List (Nat × Expr)} (label : Nat)
        (value : OpenDataTree h e) (tail : OpenDataRows t es) :
        OpenDataRows (h || t) ((label,e)::es)
end

private theorem open_data_plain_under (env : Env) (below : List Bool) {uses : Bool} {e : Expr}
    (tree : OpenDataTree uses e) : MixedMono.Plain env (true::below) e := by
  refine OpenDataTree.rec
    (motive_1 := fun _ e _ => MixedMono.Plain env (true::below) e)
    (motive_2 := fun _ r _ => MixedMono.PlainRows env (true::below) r) ?_ ?_ ?_ ?_ ?_ tree
  · simp [MixedMono.Plain]
    omega
  · intro _
    exact True.intro
  · intro _ _ _ h
    exact h
  · exact True.intro
  · intro _ _ _ _ _ _ _ ph pt
    exact ⟨ph,pt⟩

private theorem open_data_plain (env : Env) {uses : Bool} {e : Expr}
    (tree : OpenDataTree uses e) : MixedMono.Plain env [true] e :=
  open_data_plain_under env [] tree

private theorem open_data_emit_under {uses : Bool} {e : Expr} (tree : OpenDataTree uses e)
    (env : Env) {n : Nat} (bank : Nat) (below : List (MixedMono.Frame n)) :
    ∀ start p, MixedMono.emit env bank (.input 0::below) start e = some p →
      p.bounds = [] ∧
      (uses = true → CloseWrittenType.close p.body = none) ∧
      (∀ i ∈ tSlots p.body, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∀ i ∈ tSlots need.2, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∃ i, need = (0,.param i)) := by
  refine OpenDataTree.rec
    (motive_1 := fun u e _ => ∀ start p,
      MixedMono.emit env bank (.input 0::below) start e = some p →
      p.bounds = [] ∧ (u = true → CloseWrittenType.close p.body = none) ∧
      (∀ i ∈ tSlots p.body, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∀ i ∈ tSlots need.2, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∃ i, need = (0,.param i)))
    (motive_2 := fun u es _ => ∀ start p,
      MixedMono.emitRows env bank (.input 0::below) start es = some p →
      p.bounds = [] ∧ (u = true → CloseWrittenType.closeRows p.shape = none) ∧
      (∀ i ∈ ResidualComponents.rowVariables p.shape, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∀ i ∈ tSlots need.2, start ≤ i.val) ∧
      (∀ need ∈ p.needs, ∃ i, need = (0,.param i))) ?_ ?_ ?_ ?_ ?_ tree
  · intro start p hit
    rw [MixedMono.emit] at hit
    change (if room : start<n then some (⟨.param ⟨start,room⟩,[],[(0,.param ⟨start,room⟩)]⟩ :
      Lexical.Packet n) else none) = some p at hit
    split at hit
    · rename_i room
      cases hit
      refine ⟨rfl,fun _ => rfl,?_,?_,?_⟩
      · intro i used
        have eq : i = ⟨start,room⟩ := by
          simpa only [tSlots,ResidualComponents.variables,List.mem_singleton] using used
        exact eq ▸ Nat.le_refl _
      · intro need found i occurrence
        have same : need = (0,.param ⟨start,room⟩) := List.mem_singleton.mp found
        subst need
        have eq : i = ⟨start,room⟩ := by
          simpa only [tSlots,ResidualComponents.variables,List.mem_singleton] using occurrence
        exact eq ▸ Nat.le_refl _
      · intro need found
        exact ⟨_,List.mem_singleton.mp found⟩
    · contradiction
  · intro l start p hit
    rw [MixedMono.emit] at hit
    cases hit
    refine ⟨rfl,by simp,?_,by simp,by simp⟩
    intro i used
    cases l <;> simp [tSlots,Intro.literalBody,ResidualComponents.variables] at used
  · intro use rows _ ih start p hit
    rw [MixedMono.emit] at hit
    cases result : MixedMono.emitRows env bank (.input 0::below) start rows with
    | none => simp [result] at hit
    | some r =>
      simp only [result,Option.map_some,Option.some.injEq] at hit
      subst p
      obtain ⟨empty,opened,support,needSupport,flat⟩ := ih _ _ result
      refine ⟨empty,?_,support,needSupport,flat⟩
      intro active
      simp [Lexical.RowPacket.asValue,CloseWrittenType.close,opened active]
  · intro start p hit
    rw [MixedMono.emitRows] at hit
    cases hit
    exact ⟨rfl,by simp,by simp [Lexical.rowNil,ResidualComponents.rowVariables],by simp [Lexical.rowNil],by simp [Lexical.rowNil]⟩
  · intro h t e es label _ _ first more start p hit
    rw [MixedMono.emitRows] at hit
    cases head : MixedMono.emit env bank (.input 0::below) start e with
    | none => simp [head] at hit
    | some x =>
      rw [head] at hit
      cases rear : MixedMono.emitRows env bank (.input 0::below)
          (start+MixedMono.width bank e) es with
      | none =>
        change (MixedMono.emitRows env bank _ (start+MixedMono.width bank e) es).map _ = some p at hit
        simp [rear] at hit
      | some rest =>
        change (MixedMono.emitRows env bank _ (start+MixedMono.width bank e) es).map _ = some p at hit
        simp only [rear,Option.map_some,Option.some.injEq] at hit
        subst p
        obtain ⟨cleanX,openedX,xSupport,xNeed,xFlat⟩ := first _ _ head
        obtain ⟨cleanRest,openedRest,restSupport,restNeed,rFlat⟩ := more _ _ rear
        refine ⟨by simp [Lexical.rowCons,cleanX,cleanRest],?_,?_,?_,?_⟩
        · intro active
          rcases Bool.or_eq_true_iff.mp active with xOpen | restOpen
          · simp [Lexical.rowCons,CloseWrittenType.closeRows,openedX xOpen]
          · cases hx : CloseWrittenType.close x.body <;>
              simp [Lexical.rowCons,CloseWrittenType.closeRows,hx,openedRest restOpen]
        · intro i seen
          change i ∈ (tSlots x.body ++ ResidualComponents.rowVariables rest.shape) at seen
          rcases List.mem_append.mp seen with used | used
          · exact xSupport _ used
          · exact Nat.le_trans (by omega) (restSupport _ used)


        · intro need found i used
          change need ∈ x.needs ++ rest.needs at found
          rcases List.mem_append.mp found with before | after
          · exact xNeed _ before _ used
          · exact Nat.le_trans (by omega) (restNeed _ after _ used)

        · intro need found
          change need ∈ x.needs ++ rest.needs at found
          rcases List.mem_append.mp found with l | r
          · exact xFlat _ l
          · exact rFlat _ r

private theorem open_data_emit {uses : Bool} {e : Expr} (tree : OpenDataTree uses e)
    (env : Env) {n : Nat} (bank : Nat) :
    ∀ start p, MixedMono.emit env bank ([.input 0] : List (MixedMono.Frame n)) start e = some p →
      p.bounds = [] ∧
      (uses = true → CloseWrittenType.close p.body = none) ∧
      (∀ i ∈ tSlots p.body, start ≤ i.val) := by
  intro start p built
  obtain ⟨rows,op,body,_,_⟩ := open_data_emit_under tree env bank [] start p built
  exact ⟨rows,op,body⟩

/-- The outer projection is real source: it selects the first visible
field of a written record, whose value is itself an open data record. -/
def projectedOpenData (label : Nat) (fields : List (Nat × Expr)) : Expr :=
  .field (.record [(label,.record fields)]) label


/-- Compose actual written projections on any returned producer. -/
def projectedOpenValueAlong (labels : List Nat) (value : Expr) : Expr :=
  match labels with
  | [] => value
  | label::tail => .field (.record [(label,projectedOpenValueAlong tail value)]) label

def projectedOpenDataAlong (labels : List Nat) (fields : List (Nat × Expr)) : Expr :=
  projectedOpenValueAlong labels (.record fields)

private theorem projected_value_chain_plain (env : Env) {value : Expr}
    (written : MixedMono.Plain env [true] value) (labels : List Nat) :
    MixedMono.Plain env [true] (projectedOpenValueAlong labels value) := by
  induction labels with
  | nil => exact written
  | cons label rest ih => exact ⟨ih,True.intro⟩

private def ProjectionLeaf (env : Env) (n bank : Nat) (value : Expr) : Prop :=
  ∀ start p,
    MixedMono.emit env bank ([.input 0] : List (MixedMono.Frame n)) start value = some p →
      p.bounds = [] ∧ ProjectionProducer p.body ∧ CloseWrittenType.close p.body = none ∧
        ∀ k ∈ ResidualComponents.variables p.body, start ≤ k.val

private theorem projected_chain_emit (value : Expr) (env : Env) {n : Nat} (bank : Nat)
    (written : ProjectionLeaf env n bank value)
    (labels : List Nat) (first : Nat) :
    ∀ start p,
      MixedMono.emit env bank ([.input 0] : List (MixedMono.Frame n)) start
        (projectedOpenValueAlong (first::labels) value) = some p →
      ∃ keys i payload,
        keys.map Fin.val = List.range' start (labels.length+1) ∧
        p.body = .param i ∧ i.val = start ∧
        (∃ rest, keys = i::rest) ∧
        WrittenStructureReturn payload keys p.bounds ∧
        ProjectionProducer payload ∧ CloseWrittenType.close payload = none ∧
        ∀ k ∈ ResidualComponents.variables payload, start + (labels.length+1) ≤ k.val := by
  let frames : List (MixedMono.Frame n) := [.input 0]
  have layer (label : Nat) (next : Expr) (start : Nat) (p : Lexical.Packet n)
      (emitted : MixedMono.emit env bank frames start (.field (.record [(label,next)]) label) = some p) :
      ∃ (i : Fin n) (q : Lexical.Packet n),
        i.val = start ∧ MixedMono.emit env bank frames (start+1) next = some q ∧
        p.body = .param i ∧
        p.bounds = .subtype (.record (.cons label q.body .nil))
          (.record (.cons label (.param i) .nil)) :: q.bounds := by
    rw [MixedMono.emit] at emitted
    split at emitted
    · rename_i room
      cases receiver : MixedMono.emit env bank frames (start+1) (.record [(label,next)]) with
      | none => simp [receiver] at emitted
      | some packed =>
        simp only [receiver,Option.map_some,Option.some.injEq] at emitted
        subst p
        rw [MixedMono.emit] at receiver
        cases result : MixedMono.emitRows env bank frames (start+1) [(label,next)] with
        | none => simp [result] at receiver
        | some rows =>
          simp only [result,Option.map_some,Option.some.injEq] at receiver
          subst packed
          rw [MixedMono.emitRows] at result
          cases value : MixedMono.emit env bank frames (start+1) next with
          | none => simp [value] at result
          | some q =>
            rw [value] at result
            simp only [MixedMono.emitRows,Option.map_some,Option.some.injEq] at result
            subst rows
            exact ⟨⟨start,room⟩,q,rfl,rfl,rfl,by simp [Lexical.projection,Lexical.RowPacket.asValue,
              Lexical.rowCons,Lexical.rowNil]⟩
    · contradiction
  induction labels generalizing first with
  | nil =>
    intro start p emitted
    obtain ⟨i,q,atStart,got,body,rows⟩ := layer first value start p emitted
    obtain ⟨empty,shape,op,far⟩ := written _ _ got
    refine ⟨[i],i,q.body,?_,body,atStart,⟨[],rfl⟩,?_,shape,op,far⟩
    · simp [List.range'_succ,atStart]
    · rw [rows,empty]
      apply WrittenStructureReturn.last
      simp [SharedRecordCertificate.readField]
  | cons next tail ih =>
    intro start p emitted
    obtain ⟨i,q,atStart,got,body,rows⟩ :=
      layer first (projectedOpenValueAlong (next::tail) value) start p emitted
    obtain ⟨keys,j,shape,atNext,bodyQ,_,⟨rest,rfl⟩,chain,kind,op,far⟩ := ih next _ _ got
    refine ⟨i::j::rest,i,shape,?_,body,atStart,⟨j::rest,rfl⟩,?_,kind,op,?_⟩
    · rw [List.length_cons,List.range'_succ,List.map_cons,atStart,atNext]
    · rw [rows,bodyQ]
      apply WrittenStructureReturn.next _ _ _ _ _ chain
      simp [SharedRecordCertificate.readField]
    · intro k found
      have least := far k found
      simp only [List.length_cons]
      omega

private theorem value_range_prefix {n k : Nat} (keys : List (Fin n))
    (order : keys.map Fin.val = List.range' 0 k) :
    ∃ rest, List.finRange n = keys ++ rest := by
  have qty : keys.length = k := by simpa using congrArg List.length order
  have bounded : k ≤ n := by
    cases k with
    | zero => omega
    | succ m =>
      have inValues : m ∈ keys.map Fin.val := by
        rw [order,List.mem_range']
        exact ⟨m,by omega,by simp⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp inValues
      exact j.isLt
  have front : keys = (List.finRange n).take k := by
    apply List.ext_getElem
    · simp [qty,Nat.min_eq_left bounded]
    · intro i h g
      apply Fin.ext
      have ise := congrArg (fun xs => xs[i]?) order
      have hRange : i < (List.range' 0 k).length := by simpa [qty] using h
      rw [List.getElem?_eq_getElem (by simpa using h),List.getElem?_eq_getElem hRange] at ise
      simp only [Option.some.injEq,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add] at ise
      simpa [List.getElem_take,List.getElem_finRange] using ise
  exact ⟨(List.finRange n).drop k,by rw [front,List.take_append_drop]⟩

private theorem projected_structure_chain_lambda_admitted (env : Env) (first : Nat) (labels : List Nat)
    (leaf : Expr)
    (shape : ProjectionLeaf env (MixedMono.bodyWidth env (.lam (projectedOpenValueAlong (first::labels) leaf)))
      (MixedMono.bank env (.lam (projectedOpenValueAlong (first::labels) leaf))) leaf)
    (p : Lexical.Packet (MixedMono.bodyWidth env (.lam (projectedOpenValueAlong (first::labels) leaf))))
    (emitted : MixedMono.emit env (MixedMono.bank env (.lam (projectedOpenValueAlong (first::labels) leaf))) []
      0 (.lam (projectedOpenValueAlong (first::labels) leaf)) = some p) :
    AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam (projectedOpenValueAlong (first::labels) leaf)),
      p.bounds,p.body⟩ := by
  let e := projectedOpenValueAlong (first::labels) leaf
  let n := MixedMono.bodyWidth env (.lam e)
  let bank := MixedMono.bank env (.lam e)
  let frames : List (MixedMono.Frame n) := [.input 0]
  rw [MixedMono.emit] at emitted
  change (MixedMono.emit env bank frames 0 e).map _ = some p at emitted
  cases got : MixedMono.emit env bank frames 0 e with
  | none => simp [got] at emitted
  | some q =>
    simp only [got,Option.map_some,Option.some.injEq] at emitted
    subst p
    obtain ⟨keys,i,payload,order,_,_,_,chain,kind,op,far⟩ := projected_chain_emit leaf env bank shape labels first _ _ got
    apply Or.inl
    apply Or.inl
    apply written_structure_return_admitted _ kind chain (value_range_prefix keys order) op
    intro j used bad
    have v : j.val ∈ keys.map Fin.val := List.mem_map_of_mem used
    rw [order,List.mem_range'] at v
    obtain ⟨h,small,eq⟩ := v
    have away := far j bad
    omega

private theorem projected_chain_lambda_admitted (env : Env) (first : Nat) (labels : List Nat)
    {fields : List (Nat × Expr)} (data : OpenDataRows true fields)
    (p : Lexical.Packet (MixedMono.bodyWidth env (.lam (projectedOpenDataAlong (first::labels) fields))))
    (emitted : MixedMono.emit env (MixedMono.bank env (.lam (projectedOpenDataAlong (first::labels) fields))) []
      0 (.lam (projectedOpenDataAlong (first::labels) fields)) = some p) :
    AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam (projectedOpenDataAlong (first::labels) fields)),
      p.bounds,p.body⟩ := by
  apply projected_structure_chain_lambda_admitted env first labels (.record fields) _ p emitted
  intro start q found
  let src := projectedOpenValueAlong (first::labels) (.record fields)
  let n := MixedMono.bodyWidth env (.lam src)
  let bank := MixedMono.bank env (.lam src)
  change MixedMono.emit env bank ([.input 0] : List (MixedMono.Frame n)) start (.record fields) = some q at found
  have base := open_data_emit (.record data) env bank _ _ found
  rw [MixedMono.emit] at found
  cases got : MixedMono.emitRows env bank ([.input 0] : List (MixedMono.Frame n)) start fields with
  | none => simp [got] at found
  | some r =>
    simp only [got,Option.map_some,Option.some.injEq] at found
    subst q
    exact ⟨base.1,.record _,base.2.1 rfl,base.2.2⟩

/-- Arbitrarily many projection relays around a genuinely open data record
are covered by the actual public inference return. No runtime grammar is
introduced and neither the emitter nor the solver is an assumption. -/
theorem complete_projected_open_data_along (env : Env) (first : Nat) (labels : List Nat)
    {fields : List (Nat × Expr)} (data : OpenDataRows true fields)
    (target : MonoTy) (typed : Typing env (.lam (projectedOpenDataAlong (first::labels) fields)) target) :
    ∃ actual u, Impl.infer env (.lam (projectedOpenDataAlong (first::labels) fields)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language
  · exact projected_value_chain_plain env (open_data_plain env (.record data)) _
  · exact projected_chain_lambda_admitted env first labels data
  · exact typed

#print axioms complete_projected_open_data_along


/-- A projected lambda may contain the same open parameter on both axes
of its arrow. It is nevertheless an ordinary producer lower at the
projection boundary, not an incoming empty-table acceptance. -/
theorem complete_projected_open_arrow_along (env : Env) (first : Nat) (labels : List Nat)
    {body : Expr} (data : OpenDataTree true body)
    (target : MonoTy) (typed : Typing env
      (.lam (projectedOpenValueAlong (first::labels) (.lam body))) target) :
    ∃ actual u, Impl.infer env (.lam (projectedOpenValueAlong (first::labels) (.lam body))) =
      .ok actual ∧ actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language
  · apply projected_value_chain_plain
    exact open_data_plain_under env [true] data
  · intro p built
    let leaf : Expr := .lam body
    let e := projectedOpenValueAlong (first::labels) leaf
    let n := MixedMono.bodyWidth env (.lam e)
    let bank := MixedMono.bank env (.lam e)
    have shape : ProjectionLeaf env n bank leaf := by
      intro start p emitted
      rw [MixedMono.emit] at emitted
      change (MixedMono.emit env bank
        ([MixedMono.Frame.input 0,MixedMono.Frame.input 1] : List (MixedMono.Frame n))
        start body).map _ = some p at emitted
      cases got : MixedMono.emit env bank
        ([MixedMono.Frame.input 0,MixedMono.Frame.input 1] : List (MixedMono.Frame n))
        start body with
      | none => simp [got] at emitted
      | some q =>
        simp only [got,Option.map_some,Option.some.injEq] at emitted
        subst p
        obtain ⟨rows,opened,behind,needSupport,_⟩ :=
          open_data_emit_under data env bank [MixedMono.Frame.input 1] _ _ got
        refine ⟨rows,.arrow _ _,?_,?_⟩
        · have openResult := opened rfl
          cases CloseWrittenType.close (Lexical.meet (Lexical.here q.needs)) <;>
            simp [CloseWrittenType.close,openResult]
        · intro i used
          change i ∈ tSlots (Lexical.meet (Lexical.here q.needs)) ++ tSlots q.body at used
          rcases List.mem_append.mp used with fromNeed | fromResult
          · -- The record-data grammar emits only direct needs for the nearest binder.
            by_cases h : start ≤ i.val
            · exact h
            · exact False.elim
                ((record_meet_slots q.needs i (fun need mem seen =>
                  h (needSupport need mem i seen))) fromNeed)
          · exact behind i fromResult
    exact projected_structure_chain_lambda_admitted env first labels leaf shape p built
  · exact typed

#print axioms complete_projected_open_arrow_along

/-- A returned written projection of an arbitrary open data record
has a principal instance of the actual public inference result. The
condition is on source constructors only, not on a packet or solver. -/
theorem complete_projected_open_data (env : Env) (label : Nat)
    {fields : List (Nat × Expr)} (data : OpenDataRows true fields)
    (target : MonoTy) (typed : Typing env (.lam (projectedOpenData label fields)) target) :
    ∃ actual u, Impl.infer env (.lam (projectedOpenData label fields)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target :=
  complete_projected_open_data_along env label [] data target typed

#print axioms complete_projected_open_data


private theorem emitted_projection_source (env : Env) {n : Nat} (bank : Nat)
    (frames : List (MixedMono.Frame n)) (start : Nat) (e : Expr) (label : Nat) (p : Lexical.Packet n)
    (emitted : MixedMono.emit env bank frames start (.field e label) = some p) :
    ∃ (i : Fin n) (q : Lexical.Packet n), i.val = start ∧ MixedMono.emit env bank frames (start+1) e = some q ∧
      p.body = .param i ∧ p.bounds =
        .subtype q.body (.record (.cons label (.param i) .nil)) :: q.bounds := by
  rw [MixedMono.emit] at emitted
  split at emitted
  · rename_i room
    cases h : MixedMono.emit env bank frames (start+1) e with
    | none => simp [h] at emitted
    | some q =>
      simp only [h,Option.map_some,Option.some.injEq] at emitted
      subst p
      exact ⟨⟨start,room⟩,q,rfl,rfl,rfl,rfl⟩
  · contradiction

private theorem emitted_record_cons (env : Env) {n : Nat} (bank : Nat)
    (frames : List (MixedMono.Frame n)) (start : Nat) (e : Expr) (label : Nat)
    (tail : List (Nat × Expr)) (p : Lexical.Packet n)
    (emitted : MixedMono.emit env bank frames start (.record ((label,e)::tail)) = some p) :
    ∃ (h : Lexical.Packet n) (t : Lexical.RowPacket n),
      MixedMono.emit env bank frames start e = some h ∧
      MixedMono.emitRows env bank frames (start+MixedMono.width bank e) tail = some t ∧
      p.body = .record (.cons label h.body t.shape) ∧ p.bounds = h.bounds ++ t.bounds := by
  rw [MixedMono.emit] at emitted
  cases rows : MixedMono.emitRows env bank frames start ((label,e)::tail) with
  | none => simp [rows] at emitted
  | some g =>
    simp only [rows,Option.map_some,Option.some.injEq] at emitted
    subst p
    rw [MixedMono.emitRows] at rows
    cases head : MixedMono.emit env bank frames start e with
    | none => simp [head] at rows
    | some h =>
      rw [head] at rows
      cases rest : MixedMono.emitRows env bank frames (start+MixedMono.width bank e) tail with
      | none =>
        change (MixedMono.emitRows env bank frames (start+MixedMono.width bank e) tail).map _ =
          some g at rows
        simp [rest] at rows
      | some t =>
        change (MixedMono.emitRows env bank frames (start+MixedMono.width bank e) tail).map _ =
          some g at rows
        simp only [rest,Option.map_some,Option.some.injEq] at rows
        subst g
        exact ⟨h,t,rfl,rfl,rfl,rfl⟩

/-- The second projection consumes, not merely exports, the open record
obtained by the first. Sibling values can be arbitrarily nested; duplicate
labels are interpreted by the first-visible rule. -/
def liveProjectedOpenField (outer inner : Nat) (siblings : List (Nat × Expr)) : Expr :=
  .field (projectedOpenData outer ((inner,.var 0)::siblings)) inner

private theorem live_projected_open_field_admitted (env : Env) (outer inner : Nat)
    {used : Bool} {siblings : List (Nat × Expr)} (written : OpenDataRows used siblings)
    (p : Lexical.Packet (MixedMono.bodyWidth env (.lam (liveProjectedOpenField outer inner siblings))))
    (emitted : MixedMono.emit env (MixedMono.bank env (.lam (liveProjectedOpenField outer inner siblings))) []
      0 (.lam (liveProjectedOpenField outer inner siblings)) = some p) :
    AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam (liveProjectedOpenField outer inner siblings)),
      p.bounds,p.body⟩ := by
  let src := liveProjectedOpenField outer inner siblings
  let bank := MixedMono.bank env (.lam src)
  have lowerBound : 2 ≤ MixedMono.bodyWidth env (.lam src) := by
    simp [MixedMono.bodyWidth,src,liveProjectedOpenField,projectedOpenData,MixedMono.width,
      MixedMono.widths] <;>
    omega
  change MixedMono.emit env bank [] 0 (.lam src) = some p at emitted
  generalize hn : MixedMono.bodyWidth env (.lam src) = n at p emitted lowerBound ⊢
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      let frames : List (MixedMono.Frame (n+2)) := [.input 0]
      rw [MixedMono.emit] at emitted
      change (MixedMono.emit env bank frames 0 src).map _ = some p at emitted
      cases final : MixedMono.emit env bank frames 0 src with
      | none => simp [final] at emitted
      | some q =>
        simp only [final,Option.map_some,Option.some.injEq] at emitted
        subst p
        obtain ⟨i,receiver,i0,recMade,result,rows⟩ :=
          emitted_projection_source env bank frames 0 _ inner q final
        obtain ⟨j,container,j1,outerMade,receiverBody,receiverRows⟩ :=
          emitted_projection_source env bank frames 1 _ outer receiver recMade
        obtain ⟨data,empty,makeData,emptyMade,containerBody,containerRows⟩ :=
          emitted_record_cons env bank frames _ _ outer [] container outerMade
        have tree : OpenDataTree true (.record ((inner,.var 0)::siblings)) :=
          .record (.cons inner .input written)
        obtain ⟨emptyData,nonclosed,far⟩ := open_data_emit tree env bank _ _ makeData
        obtain ⟨head,tail,headMade,_,dataBody,_⟩ :=
          emitted_record_cons env bank frames _ (.var 0) inner siblings data makeData
        have headShape : ∃ a, head.body = .param a := by
          rw [MixedMono.emit] at headMade
          change (if room : 2<n+2 then some (⟨.param ⟨2,room⟩,[],[(0,.param ⟨2,room⟩)]⟩ :
            Lexical.Packet (n+2)) else none) = some head at headMade
          split at headMade
          · cases headMade
            exact ⟨_,rfl⟩
          · contradiction
        obtain ⟨a,aRead⟩ := headShape
        have bodyData : data.body = .record (.cons inner (.param a) tail.shape) := by
          rw [dataBody,aRead]
        have emptyShape : empty = Lexical.rowNil (n+2) := by
          rw [MixedMono.emitRows] at emptyMade
          exact (Option.some.inj emptyMade).symm
        have iZero : i = 0 := Fin.ext i0
        have jOne : j = 1 := Fin.ext j1
        rw [iZero] at result rows
        rw [jOne] at receiverBody receiverRows
        have payloadOpen : CloseWrittenType.closeRows (.cons inner (.param a) tail.shape) = none := by
          have h := nonclosed rfl
          rw [bodyData] at h
          cases bodyRead : CloseWrittenType.closeRows (.cons inner (.param a) tail.shape) <;>
            simp [CloseWrittenType.close,bodyRead] at h ⊢
        have avoid (b : Fin (n+2)) (small : b.val<2) :
            b ∉ ResidualComponents.variables (.record (.cons inner (.param a) tail.shape)) := by
          intro inData
          rw [← bodyData] at inData
          have h := far b inData
          omega
        apply Or.inl
        apply Or.inl
        change (readOutputNetwork (prepareOutputDecision
          ⟨n+2,q.bounds,.arrow (Lexical.meet (Lexical.here q.needs)) q.body⟩)).isSome = true
        rw [result,rows,receiverBody,receiverRows,containerBody,containerRows,bodyData,emptyData,emptyShape]
        apply live_record_projection_field_admitted _ _ outer inner a _ _ _ payloadOpen
          (avoid 0 (by change 0 < 2; decide)) (avoid 1 (by change 1 < 2; decide))
        · simp [SharedRecordCertificate.readField]
        · simp [SharedRecordCertificate.readField]

/-- A genuine two-projection source consumes a field of an open record
with arbitrary finite nested siblings. For every declarative type,
the actual public returned scheme provides a principal instance. -/
theorem complete_live_projected_open_field (env : Env) (outer inner : Nat)
    {used : Bool} {siblings : List (Nat × Expr)} (written : OpenDataRows used siblings)
    (target : MonoTy) (typed : Typing env (.lam (liveProjectedOpenField outer inner siblings)) target) :
    ∃ actual u, Impl.infer env (.lam (liveProjectedOpenField outer inner siblings)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language
  · change MixedMono.PlainRows env [true] [(outer,.record ((inner,.var 0)::siblings))]
    exact ⟨open_data_plain env (.record (.cons inner .input written)),True.intro⟩
  · exact live_projected_open_field_admitted env outer inner written
  · exact typed

#print axioms complete_live_projected_open_field


/-- A single input occurrence wrapped by any finite written-record path.
Unlike the function's type, the path may be empty. -/
def arrowInputDatum : List Nat → Expr
  | [] => .var 0
  | l::ls => .record [(l,arrowInputDatum ls)]

private theorem arrow_input_data (labels : List Nat) : OpenDataTree true (arrowInputDatum labels) := by
  induction labels with
  | nil => exact .input
  | cons l ls ih => exact .record (.cons l ih .nil)

private theorem emitted_single_field (env : Env) {n : Nat} (bank : Nat)
    (frames : List (MixedMono.Frame n)) (start : Nat) (label : Nat) (e : Expr) (p : Lexical.Packet n)
    (got : MixedMono.emit env bank frames start (.record [(label,e)]) = some p) :
    ∃ q, MixedMono.emit env bank frames start e = some q ∧
      p = (Lexical.rowCons label q (Lexical.rowNil n)).asValue := by
  rw [MixedMono.emit] at got
  cases rows : MixedMono.emitRows env bank frames start [(label,e)] with
  | none => simp [rows] at got
  | some r =>
    simp only [rows,Option.map_some,Option.some.injEq] at got
    subst p
    rw [MixedMono.emitRows] at rows
    cases made : MixedMono.emit env bank frames start e with
    | none => simp [made] at rows
    | some q =>
      simp only [made,MixedMono.emitRows,Option.map_some,Option.some.injEq] at rows
      subst r
      exact ⟨q,rfl,rfl⟩

private theorem call_meet_is_local {n : Nat} (needs : List (Lexical.Need n))
    (flat : ∀ need ∈ needs, ∃ i, need = (0,.param i)) :
    LocalCallInput (Lexical.meet (Lexical.here needs)) := by
  have leaves (d : Ty (Fin n) .demand) (seen : d ∈ Lexical.here needs) :
      ∃ i, d = .param i := by
    obtain ⟨need,used,h⟩ := List.mem_filterMap.mp seen
    obtain ⟨i,rfl⟩ := flat need used
    exact ⟨i,(Option.some.inj h).symm⟩
  have foldProof (ds : List (Ty (Fin n) .demand))
      (leaves : ∀ d ∈ ds, ∃ i, d = .param i) : LocalCallInput (Lexical.meet ds) := by
    induction ds with
    | nil => exact .top
    | cons d ds ih =>
      obtain ⟨i,rfl⟩ := leaves d List.mem_cons_self
      have tail := ih (fun e h => leaves e (List.mem_cons_of_mem _ h))
      cases ds with
      | nil => exact .slot i
      | cons e rest => exact .both (.slot i) tail
  exact foldProof _ leaves

private theorem open_data_result_shape {n : Nat} {e : Expr} (tree : OpenDataTree true e)
    (env : Env) (bank : Nat) (below : List (MixedMono.Frame n)) (start : Nat)
    (p : Lexical.Packet n) (built : MixedMono.emit env bank (.input 0::below) start e = some p) :
    (∃ i, p.body = .param i) ∨ ∃ fs, p.body = .record fs := by
  cases tree with
  | input =>
    rw [MixedMono.emit] at built
    change (if room : start<n then some (⟨.param ⟨start,room⟩,[],[(0,.param ⟨start,room⟩)]⟩ :
      Lexical.Packet n) else none) = some p at built
    split at built
    · cases built
      exact .inl ⟨_,rfl⟩
    · contradiction
  | record data =>
    rename_i fields
    rw [MixedMono.emit] at built
    cases got : MixedMono.emitRows env bank (.input 0::below) start fields with
    | none => simp [got] at built
    | some q =>
      simp only [got,Option.map_some,Option.some.injEq] at built
      subst p
      exact .inr ⟨_,rfl⟩

/-- The actual call, selecting the source lambda by a first-visible label. -/
def calledProjectedDataArrow (label : Nat) (payload : Expr) : Expr :=
  .app (.field (.record [(label,.lam payload)]) label) (.var 0)

/-- Previous single-use special case. -/
def calledProjectedOpenArrow (label : Nat) (path : List Nat) : Expr :=
  calledProjectedDataArrow label (arrowInputDatum path)

set_option maxHeartbeats 1000000 in
private theorem called_projected_arrow_admitted (env : Env) (label : Nat)
    {payload : Expr} (tree : OpenDataTree true payload)
    (p : Lexical.Packet (MixedMono.bodyWidth env (.lam (calledProjectedDataArrow label payload))))
    (emitted : MixedMono.emit env (MixedMono.bank env (.lam (calledProjectedDataArrow label payload))) []
      0 (.lam (calledProjectedDataArrow label payload)) = some p) :
    AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env (.lam (calledProjectedDataArrow label payload)),
      p.bounds,p.body⟩ := by
  let src := calledProjectedDataArrow label payload
  let bank := MixedMono.bank env (.lam src)
  have capacity : 3 ≤ MixedMono.bodyWidth env (.lam src) := by
    simp [MixedMono.bodyWidth,src,calledProjectedDataArrow,MixedMono.width,MixedMono.widths] <;> omega
  change MixedMono.emit env bank [] 0 (.lam src) = some p at emitted
  generalize hn : MixedMono.bodyWidth env (.lam src) = size at p emitted capacity ⊢
  match size, capacity with
  | 0, impossible | 1, impossible | 2, impossible => omega
  | n+3, _ =>
    let frames : List (MixedMono.Frame (n+3)) := [.input 0]
    rw [MixedMono.emit] at emitted
    change (MixedMono.emit env bank frames 0 src).map _ = some p at emitted
    cases final : MixedMono.emit env bank frames 0 src with
    | none => simp [final] at emitted
    | some q =>
      simp only [final,Option.map_some,Option.some.injEq] at emitted
      subst p
      let recv := Expr.field (.record [(label,.lam payload)]) label
      change MixedMono.emit env bank frames 0 (.app recv (.var 0)) = some q at final
      rw [MixedMono.emit] at final
      simp only [show 0+1 < n+3 from by omega,dite_true] at final
      cases function : MixedMono.emit env bank frames (0+2) recv with
      | none => simp [function] at final
      | some caller =>
        rw [function] at final
        have direct : MixedMono.demandRoot frames (.var 0) = some (0,0) := rfl
        rw [direct] at final
        simp only [Option.some.injEq] at final
        subst q
        obtain ⟨fn,container,fresh,containerMade,callerBody,callerRows⟩ :=
          emitted_projection_source env bank frames 2 _ label caller function
        obtain ⟨lambda,lambdaMade,outerPack⟩ :=
          emitted_single_field env bank frames 3 label (.lam payload) container containerMade
        rw [MixedMono.emit] at lambdaMade
        let inside : List (MixedMono.Frame (n+3)) := [.input 0,.input 1]
        change (MixedMono.emit env bank inside 3 payload).map _ = some lambda at lambdaMade
        cases dataMade : MixedMono.emit env bank inside 3 payload with
        | none => simp [dataMade] at lambdaMade
        | some data =>
          simp only [dataMade,Option.map_some,Option.some.injEq] at lambdaMade
          subst lambda
          obtain ⟨empty,opened,outSupport,needSupport,flat⟩ :=
            open_data_emit_under tree env bank [.input 1] _ _ dataMade
          let demand := Lexical.meet (Lexical.here data.needs)
          have writtenInput : LocalCallInput demand := call_meet_is_local _ flat
          have simple : (∃ i, data.body = .param i) ∨ ∃ fs, data.body = .record fs :=
            open_data_result_shape tree env bank [.input 1] 3 data dataMade
          have openArrow : CloseWrittenType.close (.arrow demand data.body) = none := by
            have result := opened rfl
            cases CloseWrittenType.close demand <;> simp [CloseWrittenType.close,result]
          have clean (i : Fin (n+3)) (small : i.val < 3) :
              i ∉ ResidualComponents.variables (.arrow demand data.body :
                Ty (Fin (n+3)) .producer) := by
            intro seen
            change i ∈ tSlots demand ++ tSlots data.body at seen
            rcases List.mem_append.mp seen with atInput | atOutput
            · exact (record_meet_slots data.needs i
                (fun need mem used => by have late := needSupport need mem i used; omega)) atInput
            · have late := outSupport i atOutput
              omega
          have same : fn = 2 := Fin.ext fresh
          rw [same] at callerBody callerRows
          have authored : caller.bounds =
              [.subtype (.record (.cons label (.arrow demand data.body) .nil))
                (.record (.cons label (.param 2) .nil))] := by
            rw [callerRows,outerPack]
            change .subtype (.record (.cons label
              (.arrow (Lexical.meet (Lexical.here data.needs)) data.body) .nil))
              (.record (.cons label (.param 2) .nil)) :: (data.bounds ++ []) = _
            rw [empty]
            rfl
          apply Or.inl
          apply Or.inl
          change (readOutputNetwork (prepareOutputDecision
            ⟨n+3, .subtype caller.body (.arrow (.param 0) (.param 1)) :: caller.bounds ++ [],_⟩)).isSome = true
          rw [callerBody,authored,List.append_nil]
          exact live_projected_arrow_demand_admitted _ label demand writtenInput data.body _
            (by simp [SharedRecordCertificate.readField]) openArrow simple clean


/-- The actual returned scheme is principal for a selected lambda invoked
with the outer binder, even when its finite data body uses the inner binder
more than once. Distinct use slots are preserved by the original return. -/
theorem complete_called_projected_data_arrow (env : Env) (label : Nat)
    {payload : Expr} (tree : OpenDataTree true payload) (target : MonoTy)
    (typed : Typing env (.lam (calledProjectedDataArrow label payload)) target) :
    ∃ actual u, Impl.infer env (.lam (calledProjectedDataArrow label payload)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language
  · change MixedMono.PlainRows env [true] [(label,.lam payload)] ∧ _
    exact ⟨⟨open_data_plain_under env [true] tree,True.intro⟩,.inl rfl⟩
  · exact called_projected_arrow_admitted env label tree
  · exact typed

/-- The earlier path specialization uses the same theorem. -/
theorem complete_called_projected_open_arrow (env : Env) (label : Nat) (path : List Nat)
    (target : MonoTy) (typed : Typing env (.lam (calledProjectedOpenArrow label path)) target) :
    ∃ actual u, Impl.infer env (.lam (calledProjectedOpenArrow label path)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target :=
  complete_called_projected_data_arrow env label (arrow_input_data path) target typed

#print axioms complete_called_projected_data_arrow
#print axioms complete_called_projected_open_arrow

/-- Open record arguments in separately allocated call packets can be
normalized jointly, even when a field computes another call. The proof
uses the real MixedMono.emit and actual returned public scheme. -/
theorem complete_allocated_port_tree (env : Env) {body : Expr} {isPort : Bool}
    (source : AllocatedPortTree 1 isPort body) (target : MonoTy)
    (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language env body
  · exact allocated_port_plain source env [true] rfl
  · exact allocated_port_lambda_admitted env source
  · exact typed

#print axioms complete_allocated_port_tree


/-- Transport the same source-grammar certificate through an actual
lexical rewrite plan. The source need not itself emit a mixed packet:
a value may be copied in scope before the verified packet is written. -/
theorem complete_planned_allocated_port_tree
    (env : Env) (body prepared : Expr) {isPort : Bool}
    (plan : ExtendedRewrite.Plan env.locals.length (.lam body) (.lam prepared))
    (grammar : AllocatedPortTree 1 isPort prepared)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ actual u, Impl.infer env (.lam body) = .ok actual ∧ actual.Instance u ∧ Subtype u target := by
  have live := AliasVariables.signaturesLive env.enums env.locals
  have sized : ExtendedRewrite.Plan (env.locals.map Binding.signature).length (.lam body) (.lam prepared) := by
    simpa only [List.length_map] using plan
  have moved : Typing env (.lam prepared) target :=
    (ExtendedRewrite.readback env.enums _ live sized target).mp typed
  have form : MixedMono.Plain env [] (.lam prepared) := allocated_port_plain grammar env [true] rfl
  obtain ⟨pack,t,read,closed,instanceAt,_⟩ :=
    MixedMono.typed_plain_has_ground_model env (.lam prepared) target form moved
  let packet : Scheme := ⟨MixedMono.bodyWidth env (.lam prepared),pack.bounds,pack.body⟩
  have admitted : AdmittedWrittenLanguage packet := allocated_port_lambda_admitted env grammar pack read
  have chosen := admitted_written_language_succeeds packet admitted ⟨t,instanceAt⟩
  have ran : MixedMono.runLexical env (.lam prepared) = some packet := by
    simp [MixedMono.runLexical,read,closed,packet,chosen]
  obtain ⟨actual,found⟩ :=
    AliasRoutes.lexical_succeeds_of_planned_lambda env body (.lam prepared) packet plan ran
  have yes : ∃ result, Impl.infer env (.lam body) = .ok result := by
    cases fast : Impl.inferFast env (.lam body) with
    | ok prior => exact ⟨prior,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error _ =>
      exact ⟨actual,Impl.keepBase _ _ _
        (by simp only [Impl.inferBase,fast,AliasRoutes.certifiedLexical_eq,found])⟩
  obtain ⟨result,hit⟩ := yes
  obtain ⟨u,instanceOf,below⟩ := returned_is_principal _ _ _ hit target typed
  exact ⟨result,u,hit,instanceOf,below⟩

#print axioms complete_planned_allocated_port_tree


/-- Nominal arms without pattern-bound payloads still have arbitrary
branch expressions in the common allocated language. Constructor and
header checks use the actual declared enum registry. -/
private def NoCodeArms (env : Env) (depth family : Nat) (arms : List (Pattern × Expr)) : Prop :=
  ∀ arm ∈ arms, MixedMono.armCodes env (some family) arm.1 = some [] ∧
    ∃ port, AllocatedPortTree depth port arm.2

private theorem no_code_arms_plain (env : Env) (flags : List Bool) (family : Nat) (arms : List (Pattern × Expr))
    (forms : NoCodeArms env flags.length family arms) :
    MixedMono.PlainArms env flags (some family) arms := by
  induction arms with
  | nil => exact True.intro
  | cons first more ih =>
    obtain ⟨p,term⟩ := first
    obtain ⟨read,port,form⟩ := forms (p,term) List.mem_cons_self
    exact ⟨[],read,allocated_port_plain form env flags rfl,
      ih (fun arm used => forms arm (List.mem_cons_of_mem _ used))⟩

private theorem no_code_arm_flow {n : Nat} (env : Env) (depth family bank : Nat)
    (frames : List (MixedMono.Frame n)) (imports : List (Fin n))
    (count : frames.length = depth) (inputs : ScopedFrames imports frames)
    (root : Ty (Fin n) .producer) (arms : List (Pattern × Expr))
    (forms : NoCodeArms env depth family arms) :
    ∀ start, Past imports start → ∀ p,
      MixedMono.emitArms env bank frames (some family) root start arms = some p →
      Flow imports start (start+MixedMono.armWidths bank arms) p := by
  induction arms with
  | nil =>
    intro start past p built
    rw [MixedMono.emitArms] at built
    cases built
    constructor <;> simp [tSlots,ResidualComponents.variables]
  | cons head more ih =>
    obtain ⟨pat,term⟩ := head
    intro start past p built
    obtain ⟨code,port,form⟩ := forms (pat,term) List.mem_cons_self
    rw [MixedMono.emitArms,code] at built
    let cut := start+MixedMono.width bank term
    have order : start ≤ cut := by dsimp [cut]; omega
    have later : Past imports cut := fun i seen => Nat.lt_of_lt_of_le (past i seen) order
    change (do
      let head ← MixedMono.emit env bank frames start term
      let tail ← MixedMono.emitArms env bank frames (some family) root cut more
      some (MixedMono.unionArms head tail)) = some p at built
    cases first : MixedMono.emit env bank frames start term with
    | none => rw [first] at built; contradiction
    | some value =>
      rw [first] at built
      cases next : MixedMono.emitArms env bank frames (some family) root cut more with
      | none => rw [next] at built; contradiction
      | some rest =>
        rw [next] at built
        have eq : some (MixedMono.unionArms value rest) = some p := built
        have read := Option.some.inj eq
        subst p
        have hf := (allocated_tree_flow form env bank frames count imports inputs _ past _ first).1
        have ht := ih (fun arm seen => forms arm (List.mem_cons_of_mem _ seen)) cut later _ next
        have joined := flow_disjoint_concat value rest (MixedMono.unionArms value rest) past hf ht order
          (by dsimp [cut]; omega) rfl rfl rfl
        simpa only [cut,MixedMono.armWidths,Nat.add_assoc] using joined

private def addNominal {n : Nat} (i : Fin n) (family : Nat) (p : Lexical.Packet n) : Lexical.Packet n :=
  ⟨p.body,.subtype (.param i) (.nominal family)::p.bounds,p.needs⟩

private theorem nominal_constraint_on_import {n lo hi : Nat} {imports : List (Fin n)}
    (p : Lexical.Packet n) (flow : Flow imports lo hi p)
    (past : Past imports lo) (i : Fin n) (imported : i ∈ imports) (family : Nat) :
    Flow imports lo hi (addNominal i family p) := by
  refine ⟨flow.body,?_,flow.needs,?_⟩
  · intro r found j used
    rcases List.mem_cons.mp found with atHead | later
    · subst r
      have same : j = i := by simpa [authoredRowSlots,ResidualComponents.variables] using used
      exact .inr (same.symm ▸ imported)
    · exact flow.bounds r later j used
  · intro r found
    rcases List.mem_cons.mp found with atHead | later
    · subst r
      exact .inl (.basic (.nominalSub i family))
    · apply transfer_flow_row (p := p) (q := addNominal i family p)
        (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ _ h => h) ?_ (flow.forms r later)
      intro j range priv other seen fresh
      rcases List.mem_cons.mp seen with top | before
      · subst other
        apply clean_local_input_of_absent
        intro mis
        have same : j = i := by simpa [authoredRowSlots,ResidualComponents.variables] using mis
        have older := past i imported
        have lower := range.1
        rw [same] at lower
        omega
      · exact False.elim (fresh before)

private theorem allocated_enum_flow {n depth : Nat} (env : Env) (family bank : Nat)
    (src : Expr) (arms : List (Pattern × Expr)) (shape : AllocatedPortTree depth true src)
    (branch : NoCodeArms env depth family arms)
    (head : MixedMono.caseHead env arms = some (some family))
    (frames : List (MixedMono.Frame n)) (imports : List (Fin n)) (count : frames.length = depth)
    (inputs : ScopedFrames imports frames) (start : Nat) (past : Past imports start)
    (p : Lexical.Packet n) (emitted : MixedMono.emit env bank frames start (.caseE src arms) = some p) :
    Flow imports start (start+MixedMono.width bank (.caseE src arms)) p := by
  have hasFamily := MixedMono.header_has_family env family (MixedMono.caseHead_nominal env arms family head)
  have a (b : Expr) (eq : arms = [(.wildcard,b)]) : False := by
    rw [eq] at hasFamily
    contradiction
  have b (e : Expr) (eq : arms = [(.bind,e)]) : False := by
    rw [eq] at hasFamily
    contradiction
  rw [MixedMono.emit.eq_11 env bank frames start src arms a b,head] at emitted
  let cut := start+MixedMono.width bank src
  let hi := cut+MixedMono.armWidths bank arms
  have firstOrder : start ≤ cut := by dsimp [cut]; omega
  have secondOrder : cut ≤ hi := by dsimp [hi]; omega
  change (do
    let x ← MixedMono.emit env bank frames start src
    let y ← MixedMono.emitArms env bank frames (some family) x.body cut arms
    some (MixedMono.enumPacket family x y)) = some p at emitted
  cases first : MixedMono.emit env bank frames start src with
  | none => rw [first] at emitted; contradiction
  | some value =>
    rw [first] at emitted
    change (MixedMono.emitArms env bank frames (some family) value.body cut arms >>= fun y =>
      some (MixedMono.enumPacket family value y)) = some p at emitted
    cases seen : MixedMono.emitArms env bank frames (some family) value.body cut arms with
    | none => rw [seen] at emitted; contradiction
    | some results =>
      rw [seen] at emitted
      have eq : some (MixedMono.enumPacket family value results) = some p := emitted
      have same := Option.some.inj eq
      subst p
      obtain ⟨startFlow,isPort⟩ := allocated_tree_flow shape env bank frames count imports inputs start past value first
      obtain ⟨i,slot⟩ := isPort rfl
      have exported : i ∈ tSlots value.body := by simp [slot,tSlots,ResidualComponents.variables]
      have visible : ScopedFrames (imports++[i]) frames := by
        intro frm used
        rcases inputs frm used with old | ⟨j,seen,eq⟩
        · exact .inl old
        · exact .inr ⟨j,List.mem_append_left _ seen,eq⟩
      have nextPast : Past (imports++[i]) cut := by
        intro j used
        rcases List.mem_append.mp used with old | fresh
        · exact Nat.lt_of_lt_of_le (past j old) firstOrder
        · have eq := List.mem_singleton.mp fresh
          subst j
          exact support_in_shift (startFlow.body i exported) past firstOrder
      have later := no_code_arm_flow env depth family bank frames (imports++[i]) count visible
        value.body arms branch cut nextPast results seen
      have checked := nominal_constraint_on_import results later nextPast i (by simp) family
      let q := MixedMono.joinLet value (addNominal i family results)
      let real := MixedMono.enumPacket family value results
      have combined : Flow imports start hi q :=
        flow_join_window value _ _ past startFlow checked firstOrder secondOrder
          (fun j h => by simpa only [List.mem_singleton.mp h] using exported)
          (fun _ h => .inr h) rfl rfl
      have sameRows (r : Bound (Fin n)) : r ∈ q.bounds ↔ r ∈ real.bounds := by
        simp only [q,real,MixedMono.joinLet,MixedMono.enumPacket,addNominal,slot,List.mem_append,List.mem_cons]
        exact or_left_comm
      have reorder : Flow imports start hi real := by
        refine ⟨combined.body,fun r used => combined.bounds r ((sameRows r).mpr used),combined.needs,?_⟩
        intro r used
        apply transfer_flow_row (p := q) (q := real) (fun r h => (sameRows r).mp h) (Nat.le_refl _) (Nat.le_refl _)
          (fun _ _ h => h)
        · intro _ _ _ r atReal noBefore
          exact False.elim (noBefore ((sameRows r).mpr atReal))
        · exact combined.forms r ((sameRows r).mpr used)
      simpa only [hi,cut,MixedMono.width,Nat.add_assoc] using reorder

/-- A typed lambda with a nominal case, arbitrary validated zero-binder
arms, and allocated scrutinee and arm source trees admits the actual
common graph. Constructor checks are the authored ones, and the returned
principal scheme belongs to the original source. -/
theorem complete_allocated_nominal_case (env : Env) (family : Nat) (src : Expr)
    (arms : List (Pattern × Expr))
    (header : MixedMono.caseHead env arms = some (some family))
    (source : AllocatedPortTree 1 true src)
    (branches : ∀ arm ∈ arms, MixedMono.armCodes env (some family) arm.1 = some [] ∧
      ∃ port, AllocatedPortTree 1 port arm.2)
    (target : MonoTy) (typed : Typing env (.lam (.caseE src arms)) target) :
    ∃ actual u, Impl.infer env (.lam (.caseE src arms)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  apply complete_mixed_lambda_on_written_language env _ _ _ target typed
  · have familySeen := MixedMono.header_has_family env family (MixedMono.caseHead_nominal env arms family header)
    have a (b : Expr) (eq : arms = [(.wildcard,b)]) : False := by rw [eq] at familySeen; contradiction
    have b (e : Expr) (eq : arms = [(.bind,e)]) : False := by rw [eq] at familySeen; contradiction
    change MixedMono.Plain env [true] (.caseE src arms)
    rw [MixedMono.Plain.eq_11 env [true] src arms a b]
    exact ⟨allocated_port_plain source env [true] rfl, some family,header,no_code_arms_plain env [true] family arms branches⟩
  · intro p built
    let term := Expr.lam (.caseE src arms)
    let bank := MixedMono.bank env term
    let frames : List (MixedMono.Frame (MixedMono.bodyWidth env term)) := [.input 0]
    rw [MixedMono.emit] at built
    change (MixedMono.emit env bank frames 0 (.caseE src arms)).map _ = some p at built
    cases h : MixedMono.emit env bank frames 0 (.caseE src arms) with
    | none => simp [h] at built
    | some raw =>
      simp only [h,Option.map_some,Option.some.injEq] at built
      subst p
      have inputs : ScopedFrames [] frames := by
        intro k seen
        rcases List.mem_singleton.mp seen with rfl
        exact .inl ⟨0,rfl⟩
      have authored := allocated_enum_flow env family bank src arms source branches header frames [] rfl inputs
        0 (by simp [Past]) raw h
      have closed := abstract_flow raw authored
      -- Use exactly the same final admission argument as the other port trees.
      exact allocated_flow_admitted closed

#print axioms complete_allocated_nominal_case

end AllocatedPortTree

/-- A default-only multi-arm case uses one shared scrutinee before any
branch result is joined. A syntactically permitted preparation plus
admission of the actual written rows suffices for the public entry:
neither successful emission nor a successful candidate is an input. -/
theorem complete_mixed_planned_default_on_written_language (env : Env) (src prepared : Expr)
    (first second : Pattern × Expr) (tail : List (Pattern × Expr))
    (defaultOnly : (MixedMono.firstFamily (first::second::tail)).isNone = true)
    (plan : ExtendedRewrite.Plan env.locals.length (.caseE src (first::second::tail)) prepared)
    (form : MixedMono.Plain env [] prepared)
    (language : ∀ p : Lexical.Packet (MixedMono.bodyWidth env prepared),
      MixedMono.emit env (MixedMono.bank env prepared) [] 0 prepared = some p →
      AdmittedWrittenLanguage ⟨MixedMono.bodyWidth env prepared,p.bounds,p.body⟩)
    (target : MonoTy) (typed : Typing env (.caseE src (first::second::tail)) target) :
    ∃ actual u, Impl.infer env (.caseE src (first::second::tail)) = .ok actual ∧
      actual.Instance u ∧ Subtype u target := by
  let source := Expr.caseE src (first::second::tail)
  have live := AliasVariables.signaturesLive env.enums env.locals
  have sized : ExtendedRewrite.Plan (env.locals.map Binding.signature).length source prepared := by
    simpa only [List.length_map] using plan
  have moved : Typing env prepared target :=
    (ExtendedRewrite.readback env.enums _ live sized target).mp typed
  obtain ⟨p,v,emitted,closed,inst,_⟩ :=
    MixedMono.typed_plain_has_ground_model env prepared target form moved
  let packet : Scheme := ⟨MixedMono.bodyWidth env prepared,p.bounds,p.body⟩
  have witnessed : LexicalWitness.hasWitness packet = true :=
    admitted_written_language_succeeds packet (language p emitted) ⟨v,inst⟩
  have runMixed : MixedMono.runLexical env prepared = some packet := by
    simp [MixedMono.runLexical,emitted,closed,packet,witnessed]
  obtain ⟨s,ran⟩ :=
    AliasRoutes.lexical_succeeds_of_planned_default env src prepared first second tail packet
      defaultOnly plan runMixed
  have accepted : ∃ actual, Impl.infer env source = .ok actual := by
    cases fast : Impl.inferFast env source with
    | ok actual => exact ⟨actual,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error reason =>
      exact ⟨s,Impl.keepBase _ _ _ (by
        simp only [Impl.inferBase,fast,AliasRoutes.certifiedLexical_eq,source,ran])⟩
  obtain ⟨actual,found⟩ := accepted
  obtain ⟨u,player,below⟩ := returned_is_principal env source actual found target typed
  exact ⟨actual,u,found,player,below⟩

#print axioms complete_mixed_planned_default_on_written_language

private theorem complete_planned_bounded_value_from_model_policy (env : Env) (source body target : Expr) (rhs : Scheme)
    (isValue : source.isValue = true) (returned : Impl.infer env source = .ok rhs)
    (notAnnotation : BoundlessLet.fromScheme rhs = none)
    (plan : ExtendedRewrite.Plan (AliasRoutes.arity env) body target)
    (plain : MixedMono.Plain env [false] target)
    (policy : ∀ pkt, MixedMono.emitBounded env rhs target = some pkt →
      let s : Scheme := ⟨MixedMono.boundedWidth env rhs target,pkt.bounds,pkt.body⟩
      (∃ t, s.Instance t) → LexicalWitness.hasWitness s = true)
    (t : MonoTy) (typed : Typing env (.letE source body) t) :
    ∃ actual u, Impl.infer env (.letE source body) = .ok actual ∧
      actual.Instance u ∧ Subtype u t := by
  have positive : ∀ u, Typing env source u → ∃ v, rhs.Instance v ∧ Subtype v u :=
    ApplyPrincipal.returned_is_principal env source rhs returned
  have negative : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) source d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d := by
    intro d checked
    obtain ⟨u,proof,accepted⟩ := ApplyPrincipal.root_demand_factors env source d checked
    obtain ⟨v,member,below⟩ := positive u proof
    exact ⟨v,member,below CastTable.empty d accepted⟩
  obtain ⟨u,alive⟩ := BoundlessLet.rhs_typable env source body t typed
  have live := AliasVariables.liveCons (AliasVariables.signaturesLive env.enums env.locals)
    ⟨u,BindingTyping.poly alive⟩
  have resolved : LocalTyping env.enums (MixedMono.boundedCtx env source) target t :=
    (ExtendedRewrite.readback env.enums _ live (by simpa only [MixedMono.boundedCtx,SharedMono.scopeWith,
      AliasRoutes.arity,List.length_cons,List.length_map] using plan) t).mp
        (BoundlessLet.body_in_value_scope env source body t typed)
  obtain ⟨packet,witness,emits,closed,valid,_⟩ :=
    MixedMono.bounded_plain_has_ground_model env rhs source target plain positive negative t resolved
  let s : Scheme := ⟨MixedMono.boundedWidth env rhs target,packet.bounds,packet.body⟩
  have inhabited : LexicalWitness.hasWitness s = true :=
    policy packet emits ⟨witness,valid⟩
  have got : MixedMono.runBounded env rhs target = some s := by
    simp [MixedMono.runBounded,emits,closed,inhabited,s]
  obtain ⟨chosen,works⟩ := AliasRoutes.bounded_succeeds_of_planned env rhs body target s plan got
  have final : Impl.infer env (.letE source body) = .ok chosen := by
    rw [Impl.infer_value_let env source body isValue]
    simp [returned,notAnnotation,Impl.finishBoundedValue,works]
  obtain ⟨subordinate,instanceOf,below⟩ :=
    ApplyPrincipal.returned_is_principal env (.letE source body) chosen final t typed
  exact ⟨chosen,subordinate,final,instanceOf,below⟩

/-- When the chosen mixed-scope program belongs to a proved constraint
language, the actual infer entry succeeds for a declarative type. No
successful body emission, proposed instance, or solver success is a
premise. The remaining condition refers to the emitted language. -/
theorem complete_planned_bounded_value (env : Env) (source body target : Expr) (rhs : Scheme)
    (isValue : source.isValue = true) (returned : Impl.infer env source = .ok rhs)
    (notAnnotation : BoundlessLet.fromScheme rhs = none)
    (plan : ExtendedRewrite.Plan (AliasRoutes.arity env) body target)
    (plain : MixedMono.Plain env [false] target)
    (graph : ∀ pkt, MixedMono.emitBounded env rhs target = some pkt →
      AcceptedBoundedLanguage ⟨MixedMono.boundedWidth env rhs target,pkt.bounds,pkt.body⟩)
    (t : MonoTy) (typed : Typing env (.letE source body) t) :
    ∃ actual u, Impl.infer env (.letE source body) = .ok actual ∧
      actual.Instance u ∧ Subtype u t := by
  apply complete_planned_bounded_value_from_model_policy env source body target rhs
    isValue returned notAnnotation plan plain _ t typed
  intro p emitted
  exact accepted_bounded_language_succeeds _ (graph p emitted)

#print axioms complete_planned_bounded_value


/-- Induction step for the public value-only let. Completeness for the
smaller RHS supplies its actual scheme. The annotation case transports
typing to the extended signature environment; the bounded case
reconstructs a finite model for the planned body before checking the
written constraint language. Neither branch assumes a successful let. -/
theorem complete_value_let_on_written_language (env : Env) (rhs body : Expr)
    (value : rhs.isValue = true)
    (rhsComplete : ∀ r, Typing env rhs r → ∃ scheme, Impl.infer env rhs = .ok scheme)
    (bodyComplete : ∀ (scheme : Scheme) (sig : Signature),
      Impl.infer env rhs = .ok scheme → BoundlessLet.fromScheme scheme = some sig →
      ∀ out, Typing (BoundlessLet.extend env sig) body out →
        ∃ actual, Impl.infer (BoundlessLet.extend env sig) body = .ok actual)
    (boundedBody : ∀ scheme, Impl.infer env rhs = .ok scheme →
      BoundlessLet.fromScheme scheme = none →
      ∃ prepared, ExtendedRewrite.Plan (AliasRoutes.arity env) body prepared ∧
        MixedMono.Plain env [false] prepared ∧
        ∀ p, MixedMono.emitBounded env scheme prepared = some p →
          AdmittedWrittenLanguage ⟨MixedMono.boundedWidth env scheme prepared,p.bounds,p.body⟩)
    (out : MonoTy) (typed : Typing env (.letE rhs body) out) :
    ∃ actual u, Impl.infer env (.letE rhs body) = .ok actual ∧
      actual.Instance u ∧ Subtype u out := by
  obtain ⟨r,right⟩ := BoundlessLet.rhs_typable env rhs body out typed
  obtain ⟨scheme,called⟩ := rhsComplete r right
  cases convert : BoundlessLet.fromScheme scheme with
  | some sig =>
    have principal := returned_is_principal env rhs scheme called
    have sigPrincipal : ∀ t, Typing env rhs t → ∃ u, sig.Instance u ∧ Subtype u t := by
      intro t has
      obtain ⟨u,member,below⟩ := principal t has
      exact ⟨u,(BoundlessLet.same_instances scheme sig convert u).mpr member,below⟩
    have inBody := BoundlessLet.rebind_covers env rhs body sig out sigPrincipal
      (root_demand_factors env rhs) typed
    obtain ⟨actual,found⟩ := bodyComplete scheme sig called convert out inBody
    have letPublic : Impl.infer env (.letE rhs body) = .ok actual := by
      simp [Impl.infer_value_let env rhs body value,called,convert,found]
    obtain ⟨u,one,below⟩ := returned_is_principal _ _ _ letPublic out typed
    exact ⟨actual,u,letPublic,one,below⟩
  | none =>
    obtain ⟨prepared,plan,plain,member⟩ := boundedBody scheme called convert
    apply complete_planned_bounded_value_from_model_policy env rhs body prepared scheme
      value called convert plan plain _ out typed
    intro packet emits
    exact admitted_written_language_succeeds _ (member packet emits)

#print axioms complete_value_let_on_written_language

end Yulang.Goal.ApplyPrincipal

namespace Yulang.Goal.FiniteSelfCall

/-! A finite obstruction for self-application. This is a declarative proof
about every finite source model, rather than a recognizer in inference. -/

def self : Expr := .lam (.app (.var 0) (.var 0))
def term : Expr := .app self self

private def LambdaView (enums : List EnumDecl) (ctx : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p,e with
  | .producer,.lam body =>
    ∃ d : Demand, ∃ u : MonoTy, LocalTyping enums (.parameter d::ctx) body u ∧ Subtype (.arrow d u) t
  | _,_ => True

private theorem lambda_view {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (derivation : LocalTyping enums ctx e t) :
    LambdaView enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} type _ => LambdaView enums scope e type)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := derivation)
  all_goals try (intros; exact True.intro)
  case lam => intro _ d u e typed _; exact ⟨d,u,typed,Order.subtype_refl _⟩
  case subsume =>
    intro scope e t u _ below ih
    cases e <;> try exact True.intro
    obtain ⟨d,r,typed,sub⟩ := ih
    exact ⟨d,r,typed,Order.subtype_trans sub below⟩
  case var => intro p; cases p <;> intros <;> trivial
  case letValue => intro p; cases p <;> intros <;> trivial
  case letMono => intro p; cases p <;> intros <;> trivial
  case field => intro p; cases p <;> intros <;> trivial

private def ApplicationView (enums : List EnumDecl) (ctx : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p,e with
  | .producer,.app fn arg =>
    ∃ d : Demand, ∃ u : MonoTy, LocalTyping enums ctx fn (.arrow d u : MonoTy) ∧
      LocalTyping enums ctx arg d ∧ Subtype u t
  | _,_ => True

private theorem app_view {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (derivation : LocalTyping enums ctx e t) :
    ApplicationView enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} t _ => ApplicationView enums scope e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := derivation)
  all_goals try (intros; exact True.intro)
  case app => intro _ f arg d u fn a _ _; exact ⟨d,u,fn,a,Order.subtype_refl _⟩
  case subsume =>
    intro scope e u v _ below ih
    cases e <;> try exact True.intro
    obtain ⟨d,r,head,arg,sub⟩ := ih
    exact ⟨d,r,head,arg,Order.subtype_trans sub below⟩
  case var => intro p; cases p <;> intros <;> trivial
  case letValue => intro p; cases p <;> intros <;> trivial
  case letMono => intro p; cases p <;> intros <;> trivial
  case field => intro p; cases p <;> intros <;> trivial

private def PreservesChecks (value : MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | .producer,t => ∀ need, Accepts CastTable.empty t need → Accepts CastTable.empty value need
  | .demand,d => Accepts CastTable.empty value d

private def VariableView (ctx : List Binding) (e : Expr) {p : Polarity} (t : Ty Empty p) : Prop :=
  e = .var 0 → ∀ d, ctx[0]? = some (.parameter d) →
      ∀ v, Accepts CastTable.empty v d → PreservesChecks v t

private theorem variable_view {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (derivation : LocalTyping enums ctx e t) :
    VariableView ctx e t := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} t _ => VariableView scope e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := derivation)
  all_goals try (intros; exact True.intro)
  case var =>
    intro p scope i b t found raw _ same d agrees v fit
    cases same
    have stored := Option.some.inj (found.symm.trans agrees)
    subst b
    cases raw with
    | parameter promise =>
      cases p with
      | producer => exact fun need allow k q hit => fit k q (promise _ k q (allow k q hit))
      | demand => exact fun k q hit => fit k q (promise _ k q hit)
  case subsume =>
    intro scope e u v _ below ih same d agrees arg fits need accepted
    exact ih same d agrees arg fits need (below _ _ accepted)
  case check =>
    intro scope e u need _ below ih same d agrees arg fits
    exact ih same d agrees arg fits need below
  all_goals
    simp [VariableView]

theorem body_makes_any_admissible_argument_self_callable (enums : List EnumDecl) (tail : List Binding)
    (domain : Demand) (output value : MonoTy)
    (body : LocalTyping enums (.parameter domain::tail) (.app (.var 0) (.var 0)) output)
    (argument : Accepts CastTable.empty value domain) :
    Accepts CastTable.empty value (.arrow value .any) := by
  obtain ⟨d,u,f,a,_⟩ := app_view body
  have acceptV : Accepts CastTable.empty value d := variable_view a rfl domain rfl value argument
  have ordinary := FunctionOrder.arrow_accepts_intro CastTable.empty d u value .any
    acceptV (FunctionOrder.acceptsAny _ _)
  exact variable_view f rfl domain rfl value argument (.arrow value .any) ordinary

theorem arrow_accepts_its_test_argument (d : Demand) (r p : MonoTy)
    (callable : Accepts CastTable.empty (.arrow d r) (.arrow p .any)) :
    Accepts CastTable.empty p d := by
  intro k q wants
  have guaranteed : (.call p .trivial : Probe).holdsAt CastTable.empty (k+1)
      (.arrow p .any : Demand) := by
    exact ⟨fun _ test => test,True.intro⟩
  exact (callable (k+1) (.call p .trivial) guaranteed).1 q wants

/-- The two open instances in a derivation of Ω can be merged to one
exact self-lambda arrow, but only if that finite producer meets its
own input requirement. This does not assume recursive types and
does not decide whether such a finite arrow exists. -/
theorem omega_typable_iff_finite_self_argument (env : Env) :
    (∃ r, Typing env term r) ↔
      ∃ d : Demand, ∃ r : MonoTy, Typing env self (.arrow d r) ∧
        Accepts CastTable.empty (.arrow d r) d := by
  constructor
  · rintro ⟨_,typed⟩
    obtain ⟨appD,appR,haveFn,haveArg,_⟩ := app_view typed
    obtain ⟨leftD,leftR,leftBody,leftSub⟩ := lambda_view haveFn
    obtain ⟨value,typedValue,chosen⟩ :=
      ApplyPrincipal.root_demand_factors env self appD haveArg
    have takes := FunctionOrder.sub_arrow_accepts_argument leftSub chosen
    have loops := body_makes_any_admissible_argument_self_callable env.enums _ leftD leftR value leftBody takes
    obtain ⟨rightD,rightR,rightBody,rightSub⟩ := lambda_view typedValue
    have callable := rightSub CastTable.empty (.arrow value .any) loops
    have incoming := arrow_accepts_its_test_argument rightD rightR value callable
    exact ⟨rightD,rightR,LocalTyping.lam rightBody,rightSub CastTable.empty rightD incoming⟩
  · rintro ⟨d,r,typed,fit⟩
    exact ⟨r,LocalTyping.app typed (LocalTyping.check typed fit)⟩


def rootCalls : Demand → List (MonoTy × Demand)
  | .arrow a result => [(a,result)]
  | .inter l r => rootCalls l ++ rootCalls r
  | _ => []

private def EdgeProperty (v a : MonoTy) (r : Demand) {p : Polarity} (s : Ty Empty p) : Prop :=
  match p,s with
  | .producer,_ => True
  | .demand,d => Accepts CastTable.empty v d → (a,r) ∈ rootCalls d →
      Accepts CastTable.empty v (.arrow a r)

theorem accepts_root_call (d : Demand) (v : MonoTy) (needed : Accepts CastTable.empty v d)
    (a : MonoTy) (r : Demand) (offered : (a,r) ∈ rootCalls d) :
    Accepts CastTable.empty v (.arrow a r) := by
  suffices all : EdgeProperty v a r d by exact all needed offered
  apply Ty.rec (motive_1 := fun _ t => EdgeProperty v a r t)
    (motive_2 := fun _ _ => True) (t := d)
  case arrow =>
    intro p input result _ _
    cases p with
    | producer => exact True.intro
    | demand =>
      intro accepted membership
      rw [rootCalls] at membership
      have equal : (a,r) = ((input,result) : MonoTy × Demand) :=
        List.mem_singleton.mp membership
      cases equal
      exact accepted
  case inter =>
    intro l right atL atR accepted member
    have h := (Order.accepts_inter_iff _ _ _ _).mp accepted
    have relevant : (a,r) ∈ rootCalls l ++ rootCalls right := by simpa only [rootCalls] using member
    rcases List.mem_append.mp relevant with hl | hr
    · exact atL h.1 hl
    · exact atR h.2 hr
  all_goals try (intros; exact True.intro)
  all_goals (intro p; cases p) <;> simp [EdgeProperty,rootCalls]

theorem self_argument_closes_written_domains (d : Demand) (r : MonoTy)
    (selfFits : Accepts CastTable.empty (.arrow d r) d)
    (a : MonoTy) (out : Demand) (written : (a,out) ∈ rootCalls d) :
    Accepts CastTable.empty a d := by
  have arrowFits := accepts_root_call d (.arrow d r) selfFits a out written
  intro k q test
  have trivial : Probe.holdsAt CastTable.empty (k+1) (.arrow a out : Demand) (.call a .trivial) :=
    ⟨fun _ obs => obs,CastExtension.triv CastTable.empty (k+1) out⟩
  exact (arrowFits (k+1) (.call a .trivial) trivial).1 q test

def counterArrow : MonoTy := .arrow .never .never

def CallOnly : Demand → Prop
  | .any | .arrow _ _ => True
  | .inter lhs rhs => CallOnly lhs ∧ CallOnly rhs
  | _ => False

private def ArrowMatch (d : Demand) (r : MonoTy) {p : Polarity} (t : Ty Empty p) : Prop :=
  match p,t with
  | .producer,_ => True
  | .demand,target => Accepts CastTable.empty (.arrow d r) target → CallOnly target

theorem only_calls_of_arrow (d : Demand) (r : MonoTy) (target : Demand)
    (fit : Accepts CastTable.empty (.arrow d r) target) : CallOnly target := by
  suffices all : ArrowMatch d r target by exact all fit
  apply Ty.rec (motive_1 := fun _ t => ArrowMatch d r t) (motive_2 := fun _ _ => True) (t := target)
  case int =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 .int (Or.inl rfl)
  case bool =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 .bool (Or.inl rfl)
  case unit =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 .unit (Or.inl rfl)
  case never =>
    intro p
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 .int True.intro
  case nominal =>
    intro p f
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 (.nominal f) (Or.inl rfl)
  case record =>
    intro p f _
    cases p with
    | producer => exact True.intro
    | demand => intro h; simp only [CallOnly]; exact h 0 .records True.intro
  case inter =>
    intro l r left right h
    have both := (Order.accepts_inter_iff _ _ _ _).mp h
    simp only [CallOnly]
    exact ⟨left both.1,right both.2⟩
  case any => intro p; cases p <;> simp [ArrowMatch,CallOnly]
  case arrow => intro p _ _ _ _; cases p <;> simp [ArrowMatch,CallOnly]
  case param => intro p impossible; exact nomatch impossible
  all_goals intros <;> exact True.intro

theorem typedSelf_forces (env : Env) (d : Demand) (r : MonoTy)
    (typed : Typing env self (.arrow d r))
    (v : MonoTy) (passes : Accepts CastTable.empty v d) :
    Accepts CastTable.empty v (.arrow v .any) := by
  obtain ⟨head,bodyTy,body,sub⟩ := lambda_view typed
  exact body_makes_any_admissible_argument_self_callable env.enums _ head bodyTy v body
    (FunctionOrder.sub_arrow_accepts_argument sub passes)



/-- A finite producer that can pass a call-head probe is a union
of actual arrows and semantic-bottom leaves. -/
inductive CallableLeaves : MonoTy → Prop
  | bottom : CallableLeaves .never
  | arrow (input : Demand) (output : MonoTy) : CallableLeaves (.arrow input output)
  | union {left right : MonoTy} : CallableLeaves left → CallableLeaves right →
      CallableLeaves (.union left right)

def leafDomainsAt : {p : Polarity} → Ty Empty p → List Demand
  | .producer, .arrow d _ => [d]
  | .producer, .union a b => leafDomainsAt a ++ leafDomainsAt b
  | _, _ => []
termination_by structural _ v => v

abbrev leafDomains := @leafDomainsAt .producer

theorem call_only_from_zero (v : MonoTy)
    (w : (.call .never .trivial : Probe).holdsAt CastTable.empty 0 v) : CallableLeaves v := by
  cases v with
  | param impossible => exact nomatch impossible
  | never => exact .bottom
  | arrow domain out => exact .arrow domain out
  | union l r =>
    have both : (.call .never .trivial : Probe).holdsAt CastTable.empty 0 l ∧
        (.call .never .trivial : Probe).holdsAt CastTable.empty 0 r := w
    exact .union (call_only_from_zero l both.1) (call_only_from_zero r both.2)
  | _ => contradiction
termination_by sizeOf v

theorem allLeaves (v a : MonoTy) (r : Demand)
    (pass : Accepts CastTable.empty v (.arrow a r)) : CallableLeaves v :=
  call_only_from_zero v (pass 0 (.call .never .trivial)
    ⟨True.intro,CastExtension.triv CastTable.empty 0 r⟩)

theorem domainOfCall {v : MonoTy} (pure : CallableLeaves v)
    (arg : MonoTy) (out : Demand) (passed : Accepts CastTable.empty v (.arrow arg out)) :
    ∀ d ∈ leafDomains v, Accepts CastTable.empty arg d := by
  induction pure with
  | bottom => simp [leafDomains,leafDomainsAt]
  | arrow d r =>
    intro required used
    change required ∈ [d] at used
    rw [List.mem_singleton] at used
    subst required
    intro k test obs
    have check : (.call arg .trivial : Probe).holdsAt CastTable.empty (k+1) (.arrow arg out : Demand) :=
      ⟨fun _ hit => hit,CastExtension.triv CastTable.empty (k+1) out⟩
    exact (passed (k+1) (.call arg .trivial) check).1 test obs
  | union left right ihL ihR =>
    have pair := (Order.accepts_union_iff _ _ _ _).mp passed
    intro d used
    rw [leafDomains,leafDomainsAt] at used
    rcases List.mem_append.mp used with l | r
    · exact ihL pair.1 d l
    · exact ihR pair.2 d r

theorem callOfDomains {v : MonoTy} (pure : CallableLeaves v) (arg : MonoTy)
    (all : ∀ d ∈ leafDomains v, Accepts CastTable.empty arg d) :
    Accepts CastTable.empty v (.arrow arg .any) := by
  induction pure with
  | bottom => exact Order.never_accepts_all_demands _ _
  | arrow d r =>
    apply FunctionOrder.arrow_accepts_intro _ d r arg .any
    · exact all d (by change d ∈ [d]; exact List.mem_cons_self)
    · exact FunctionOrder.acceptsAny _ _
  | union left right ihL ihR =>
    apply (Order.accepts_union_iff _ _ _ _).mpr
    constructor
    · exact ihL (fun d m => all d (by rw [leafDomains,leafDomainsAt]; exact List.mem_append_left _ m))
    · exact ihR (fun d m => all d (by rw [leafDomains,leafDomainsAt]; exact List.mem_append_right _ m))

theorem leafBranch {v : MonoTy} (pure : CallableLeaves v) (target : Demand)
    (passes : Accepts CastTable.empty v target) :
    ∀ domain ∈ leafDomains v, ∃ out : MonoTy, Accepts CastTable.empty (.arrow domain out) target := by
  induction pure with
  | bottom => simp [leafDomains,leafDomainsAt]
  | arrow d r =>
    intro key inside
    change key ∈ [d] at inside
    rw [List.mem_singleton] at inside
    subst key
    exact ⟨r,passes⟩
  | union left right ihL ihR =>
    have pair := (Order.accepts_union_iff _ _ _ _).mp passes
    intro d found
    rw [leafDomains,leafDomainsAt] at found
    rcases List.mem_append.mp found with l | r
    · exact ihL pair.1 d l
    · exact ihR pair.2 d r

theorem emptyLeaves {v : MonoTy} (pure : CallableLeaves v) (no : leafDomains v = []) :
    ∀ d, Accepts CastTable.empty v d := by
  induction pure with
  | bottom => exact Order.never_accepts_all_demands _
  | arrow a r =>
    change [a] = [] at no
    contradiction
  | union _ _ ihL ihR =>
    intro d
    rw [leafDomains,leafDomainsAt,List.append_eq_nil_iff] at no
    exact (Order.accepts_union_iff _ _ _ _).mpr ⟨ihL no.1 d,ihR no.2 d⟩

theorem acceptsAllWritten (v : MonoTy) (d : Demand) (shape : CallOnly d)
    (all : ∀ a r, (a,r) ∈ rootCalls d → Accepts CastTable.empty v (.arrow a r)) :
    Accepts CastTable.empty v d := by
  cases d with
  | param no => exact nomatch no
  | any => exact FunctionOrder.acceptsAny _ _
  | arrow a r => exact all a r (by simp [rootCalls])
  | inter l r =>
    have both : CallOnly l ∧ CallOnly r := by simpa only [CallOnly] using shape
    apply (Order.accepts_inter_iff _ _ _ _).mpr
    exact ⟨acceptsAllWritten v l both.1 (fun a q m => all a q (by
      rw [rootCalls]; exact List.mem_append_left _ m)),
      acceptsAllWritten v r both.2 (fun a q m => all a q (by
        rw [rootCalls]; exact List.mem_append_right _ m))⟩
  | _ => simp [CallOnly] at shape
termination_by sizeOf d

def meetAll : List Demand → Demand
  | [] => .any
  | d::ds => .inter d (meetAll ds)

theorem acceptsMeetAll (v : MonoTy) (parts : List Demand) :
    Accepts CastTable.empty v (meetAll parts) ↔ ∀ d ∈ parts, Accepts CastTable.empty v d := by
  induction parts with
  | nil => simp [meetAll,FunctionOrder.acceptsAny]
  | cons head tail ih =>
    rw [meetAll,Order.accepts_inter_iff,ih]
    constructor
    · rintro ⟨left,right⟩ d found
      rcases List.mem_cons.mp found with rfl | later
      · exact left
      · exact right d later
    · intro all
      exact ⟨all head List.mem_cons_self,fun d found => all d (List.mem_cons_of_mem _ found)⟩

theorem meetRoot (parts : List Demand) {p : MonoTy} {r : Demand}
    (taken : (p,r) ∈ rootCalls (meetAll parts)) :
    ∃ d ∈ parts, (p,r) ∈ rootCalls d := by
  induction parts with
  | nil => simp [meetAll,rootCalls] at taken
  | cons head tail ih =>
    rw [meetAll,rootCalls] at taken
    rcases List.mem_append.mp taken with left | right
    · exact ⟨head,List.mem_cons_self,left⟩
    · obtain ⟨d,present,belongs⟩ := ih right
      exact ⟨d,List.mem_cons_of_mem _ present,belongs⟩

theorem rootSmaller (d : Demand) (a : MonoTy) (r : Demand)
    (written : (a,r) ∈ rootCalls d) : sizeOf a < sizeOf d := by
  cases d with
  | param no => exact nomatch no
  | arrow x y =>
    change Ty Empty .producer at x
    have eq := rootCalls.eq_1 x y
    have inside : (a,r) ∈ [(x,y)] := Eq.mp
      (congrArg (fun xs => (a,r) ∈ xs) eq) written
    have same : a = x := congrArg Prod.fst (List.mem_singleton.mp inside)
    subst a
    change sizeOf x < 1 + sizeOf Polarity.demand + sizeOf x + sizeOf y
    omega
  | inter l r' =>
    rw [rootCalls] at written
    rcases List.mem_append.mp written with left | right
    · have small := rootSmaller l a r left
      simp only [Ty.inter.sizeOf_spec]
      omega
    · have small := rootSmaller r' a r right
      simp only [Ty.inter.sizeOf_spec]
      omega
  | _ => simp [rootCalls] at written
termination_by sizeOf d

theorem leafSmaller (v : MonoTy) (d : Demand) (written : d ∈ leafDomains v) :
    sizeOf d < sizeOf v := by
  cases v with
  | param no => exact nomatch no
  | arrow x y =>
    change Ty Empty .demand at x
    change d ∈ [x] at written
    rw [List.mem_singleton] at written
    subst d
    change sizeOf x < 1 + sizeOf Polarity.producer + sizeOf x + sizeOf y
    omega
  | union l r =>
    rw [leafDomains,leafDomainsAt] at written
    rcases List.mem_append.mp written with left | right
    · have small := leafSmaller l d left
      simp only [Ty.union.sizeOf_spec]
      omega
    · have small := leafSmaller r d right
      simp only [Ty.union.sizeOf_spec]
      omega
  | _ => simp [leafDomains,leafDomainsAt] at written
termination_by sizeOf v


def writtenDomains (d : Demand) : List Demand :=
  (rootCalls d).flatMap (fun edge => leafDomains edge.1)

theorem writtenDomain_iff (d leaf : Demand) :
    leaf ∈ writtenDomains d ↔
      ∃ a : MonoTy, ∃ r : Demand, (a,r) ∈ rootCalls d ∧ leaf ∈ leafDomains a := by
  rw [writtenDomains,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,r⟩,head,seen⟩
    exact ⟨a,r,head,seen⟩
  · rintro ⟨a,r,head,seen⟩
    exact ⟨(a,r),head,seen⟩

def necessitatesSelf (d : Demand) : Prop :=
  ∀ v : MonoTy, Accepts CastTable.empty v d → Accepts CastTable.empty v (.arrow v .any)

def authoredInputsFit (d : Demand) : Prop :=
  ∀ a : MonoTy, ∀ r : Demand, (a,r) ∈ rootCalls d → Accepts CastTable.empty a d

/-- For a call-only finite domain, three facts cannot hold together:
all written arguments fit the whole domain, its accepted producers
must be callable on themselves, and those arguments have bounded size.
The bound is used only for a strict structural descent, not an enumeration. -/
theorem no_closed_self_domain (bound : Nat) (d : Demand)
    (finite : ∀ a r, (a,r) ∈ rootCalls d → sizeOf a < bound)
    (shape : CallOnly d) (writtenFit : authoredInputsFit d)
    (selfTest : necessitatesSelf d) : False := by
  induction bound using Nat.strongRecOn generalizing d with
  | ind n ih =>
    have pure (a : MonoTy) (r : Demand) (fromD : (a,r) ∈ rootCalls d) : CallableLeaves a :=
      allLeaves a a r (accepts_root_call d a (writtenFit a r fromD) a r fromD)
    by_cases some : ∃ leaf, leaf ∈ writtenDomains d
    · let e := meetAll (writtenDomains d)
      have fitsE : ∀ a r, (a,r) ∈ rootCalls d → Accepts CastTable.empty a e := by
        intro a r atCall
        apply (acceptsMeetAll _ _).mpr
        intro leaf inside
        obtain ⟨b,s,atB,atLeaf⟩ := (writtenDomain_iff d leaf).mp inside
        exact domainOfCall (pure b s atB) a r (accepts_root_call d b (writtenFit b s atB) a r atCall) leaf atLeaf
      have impliesD : ∀ p, Accepts CastTable.empty p e → Accepts CastTable.empty p d := by
        intro p fits
        apply Classical.byContradiction
        intro fails
        let strong : Demand := .inter d (.arrow p .any)
        let bad : MonoTy := .arrow strong .never
        have accepts : Accepts CastTable.empty bad d := by
          apply acceptsAllWritten bad d shape
          intro a r used
          apply FunctionOrder.arrow_accepts_intro _ strong .never a r
          · apply (Order.accepts_inter_iff _ _ _ _).mpr
            refine ⟨writtenFit a r used,callOfDomains (pure a r used) p ?_⟩
            intro leaf h
            exact (acceptsMeetAll _ _).mp fits leaf ((writtenDomain_iff d leaf).mpr ⟨a,r,used,h⟩)
          · exact Order.never_accepts_all_demands _ _
        have own := arrow_accepts_its_test_argument strong .never bad (selfTest bad accepts)
        have test := ((Order.accepts_inter_iff _ _ _ _).mp own).2
        have impossibleStrong := arrow_accepts_its_test_argument strong .never p test
        exact fails ((Order.accepts_inter_iff _ _ _ _).mp impossibleStrong).1
      have eFit : authoredInputsFit e := by
        intro p result found
        apply (acceptsMeetAll _ _).mpr
        intro leaf inside
        obtain ⟨a,out,atA,atLeaf⟩ := (writtenDomain_iff d leaf).mp inside
        exact domainOfCall (pure a out atA) p result
          (accepts_root_call e a (fitsE a out atA) p result found) leaf atLeaf
      have eSelf : necessitatesSelf e := fun p fits => selfTest p (impliesD p fits)
      obtain ⟨leaf,onLeaf⟩ := some
      obtain ⟨a,q,atA,atLeaf⟩ := (writtenDomain_iff d leaf).mp onLeaf
      obtain ⟨out,atArrow⟩ := leafBranch (pure a q atA) e (fitsE a q atA) leaf atLeaf
      have eShape := only_calls_of_arrow leaf out e atArrow
      have smaller (p : MonoTy) (out : Demand) (found : (p,out) ∈ rootCalls e) :
          sizeOf p < n-1 := by
        obtain ⟨inside,foundInside,atCall⟩ := meetRoot (writtenDomains d) found
        obtain ⟨a,r,atA,atLeaf⟩ := (writtenDomain_iff d inside).mp foundInside
        have hp := rootSmaller inside p out atCall
        have hd := leafSmaller a inside atLeaf
        have ha := finite a r atA
        omega
      have descend : n-1<n := by have ha := finite a q atA; omega
      exact ih (n-1) descend e smaller eShape eFit eSelf
    · have bottomFits : Accepts CastTable.empty counterArrow d := by
        apply acceptsAllWritten _ _ shape
        intro a r used
        apply FunctionOrder.arrow_accepts_intro _ .never .never a r
        · have none : leafDomains a = [] := by
            cases domains : leafDomains a with
            | nil => rfl
            | cons leaf rest =>
              exact False.elim (some ⟨leaf,(writtenDomain_iff d leaf).mpr
                ⟨a,r,used,by rw [domains]; exact List.mem_cons_self⟩⟩)
          exact emptyLeaves (pure a r used) none .never
        · exact Order.never_accepts_all_demands _ _
      have impossible := arrow_accepts_its_test_argument .never .never counterArrow
        (selfTest counterArrow bottomFits)
      exact impossible 0 .int True.intro

theorem authoredSmall (d : Demand) : ∀ a r, (a,r) ∈ rootCalls d → sizeOf a < sizeOf d :=
  rootSmaller d

/-- The already fixed declarative core rejects Ω for every closed output,
although the function λx.x x itself is typable on suitably restricted inputs. -/
theorem omega_untypable (env : Env) : ¬ ∃ t : MonoTy, Typing env term t := by
  intro hasType
  obtain ⟨d,r,selfTyped,selfFits⟩ := (omega_typable_iff_finite_self_argument env).mp hasType
  have selfTest : necessitatesSelf d := by
    intro v fits
    exact typedSelf_forces env d r selfTyped v fits
  exact no_closed_self_domain (sizeOf d) d (authoredSmall d)
    (only_calls_of_arrow d r d selfFits) (self_argument_closes_written_domains d r selfFits) selfTest

/-- No emitted scheme for Ω has an instance, whether or not the partial
generic residual solver is able to report the negative result. -/
theorem omega_emission_has_no_instance (env : Env) (s : Scheme)
    (generated : Lexical.generateCore env term = some s) :
    ¬ ∃ t : MonoTy, s.Instance t := by
  rintro ⟨u,model⟩
  exact omega_untypable env
    ⟨u,Lexical.generated_core_sound env term s generated u model⟩

end Yulang.Goal.FiniteSelfCall

namespace Yulang.Goal.FiniteSelfCall
open Lexical SharedMono

/-- In one local self-read both signed observations belong to the same
binder: the callable producer view of an owned slot, and the local operand
demand. The issued call row restricts only the producer view of the slot. -/
structure SelfCallEdge (A : Type) where
  callable : A
  input : Ty A .demand
  output : Ty A .producer

def SelfCallEdge.domain {A : Type} (edge : SelfCallEdge A) : Ty A .demand :=
  .inter edge.input (.param edge.callable)

def SelfCallEdge.value {A : Type} (edge : SelfCallEdge A) : Ty A .producer :=
  .arrow edge.domain edge.output

def SelfCallEdge.row {A : Type} (edge : SelfCallEdge A) : Bound A :=
  .subtype (.param edge.callable) (.arrow edge.input edge.output)

/-- Any coherent signed assignment satisfying the local call row gives
a semantic self-call domain. This uses the two different interpretations
of an actual slot, linked by the fixed observation guarantee. -/
theorem SelfCallEdge.necessary {n : Nat} (edge : SelfCallEdge (Fin n))
    (a : Assignment n) (compatible : Intro.Compatible a)
    (ownRow : Apply.Holds a edge.row) :
    necessitatesSelf (edge.domain.subst a) := by
  intro v meets
  have fitted : Accepts CastTable.empty v (edge.input.subst a) ∧
      Accepts CastTable.empty v (a .demand edge.callable) :=
    (Order.accepts_inter_iff _ _ _ _).mp meets
  have forward : Accepts CastTable.empty (.arrow (edge.input.subst a) (edge.output.subst a))
      (.arrow v .any) :=
    FunctionOrder.arrow_accepts_intro _ _ _ _ _ fitted.1 (FunctionOrder.acceptsAny _ _)
  have got : Accepts CastTable.empty (a .producer edge.callable) (.arrow v .any) :=
    ownRow CastTable.empty (.arrow v .any) forward
  intro k q seen
  exact fitted.2 k q (compatible edge.callable CastTable.empty k q (got k q seen))

/-- A pair of local edges connected as a regular function call. Pattern
fields are arbitrary symbolic expressions; no source- or solver-specific
syntax, slot freshness, or bounded search is required. -/
structure SelfCallRows (n : Nat) where
  left : SelfCallEdge (Fin n)
  right : SelfCallEdge (Fin n)
  callInput : Ty (Fin n) .demand
  callOutput : Ty (Fin n) .producer

def SelfCallRows.Holds {n : Nat} (pattern : SelfCallRows n) (a : Assignment n) : Prop :=
  Apply.Holds a pattern.left.row ∧ Apply.Holds a pattern.right.row ∧
  Apply.Holds a (.subtype pattern.left.value (.arrow pattern.callInput pattern.callOutput)) ∧
  Apply.Holds a (.accepts pattern.right.value pattern.callInput)

/-- Even if the four facts are only derived by saturation, no coherent
assignment satisfies them. The test uses the demand view of exactly
the same slot whose producer view is callable. -/
theorem SelfCallRows.contradiction {n : Nat} (pattern : SelfCallRows n) (a : Assignment n)
    (well : Intro.Compatible a) (observed : pattern.Holds a) : False := by
  let l := pattern.left
  let r := pattern.right
  have leftCall := l.necessary a well observed.1
  have rightCall := r.necessary a well observed.2.1
  have function : Subtype (.arrow (l.domain.subst a) (l.output.subst a))
      (.arrow (pattern.callInput.subst a) (pattern.callOutput.subst a)) :=
    observed.2.2.1
  have argument : Accepts CastTable.empty
      (.arrow (r.domain.subst a) (r.output.subst a)) (pattern.callInput.subst a) :=
    observed.2.2.2
  have acceptsLeft := FunctionOrder.sub_arrow_accepts_argument function argument
  have rightSelf := arrow_accepts_its_test_argument _ _ _
    (leftCall (.arrow (r.domain.subst a) (r.output.subst a)) acceptsLeft)
  exact no_closed_self_domain (sizeOf (r.domain.subst a)) _ (rootSmaller _)
    (only_calls_of_arrow _ _ _ rightSelf) (self_argument_closes_written_domains _ _ rightSelf) rightCall

/-- This premise is the interface for any model-preserving propagation:
the four facts can be semantic consequences rather than literal bounds. -/
theorem SelfCallRows.no_instance_of_entails {s : Scheme}
    (pattern : SelfCallRows s.parameters)
    (forced : ∀ a : Assignment s.parameters, Intro.Compatible a → BoundModel a s.bounds → pattern.Holds a) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨t,a,well,holds,_⟩
  apply pattern.contradiction a well
  exact forced a well (fun row present => by cases row <;> exact holds _ present)

/-- A direct authored-row certificate is a special case. This data and
proof do not add a source recognizer or a public solver route. -/
structure SelfCallObstruction (s : Scheme) extends SelfCallRows s.parameters where
  leftCall : left.row ∈ s.bounds
  rightCall : right.row ∈ s.bounds
  rootFunction : Bound.subtype left.value (.arrow callInput callOutput) ∈ s.bounds
  rootArgument : Bound.accepts right.value callInput ∈ s.bounds

theorem SelfCallObstruction.no_instance {s : Scheme} (certificate : SelfCallObstruction s) :
    ¬ ∃ t, s.Instance t :=
  certificate.toSelfCallRows.no_instance_of_entails (fun _ _ checked =>
    ⟨checked _ certificate.leftCall,checked _ certificate.rightCall,
      checked _ certificate.rootFunction,checked _ certificate.rootArgument⟩)

end Yulang.Goal.FiniteSelfCall

namespace Yulang.Goal.ApplyPrincipal

/-- A certified source preparation and a definite common graph on its
actual authored lexical packet suffice at the original public entry.
No success of the prepared solver or of the earlier source path is
assumed; the principal instance is from whichever scheme actually wins. -/
theorem complete_common_planned_lambda (env : Env) (body prepared : Expr) (packet : Scheme)
    (plan : ExtendedRewrite.Plan env.locals.length (.lam body) prepared)
    (emitted : Lexical.generate env prepared = some packet)
    (ready : CommonDecides packet) (target : MonoTy)
    (typed : Typing env (.lam body) target) :
    ∃ result u, Impl.infer env (.lam body) = .ok result ∧
      result.Instance u ∧ Subtype u target := by
  have live := AliasVariables.signaturesLive env.enums env.locals
  have sized : ExtendedRewrite.Plan (env.locals.map Binding.signature).length (.lam body) prepared := by
    simpa only [List.length_map] using plan
  have equivalent := ExtendedRewrite.readback env.enums _ live sized target
  have moved : Typing env prepared target := equivalent.mp typed
  obtain ⟨v,model,_⟩ := LexicalCoverage.lexical_packet_covers env prepared packet target emitted moved
  have certified := common_decides_witness packet ready ⟨v,model⟩
  have original : LexicalWitness.run env prepared = some packet := by
    simp [LexicalWitness.run,emitted,certified]
  let execute : Expr → Option Scheme := fun e =>
    match LexicalWitness.run env e with
    | some got => some got
    | none => MixedMono.runLexical env e
  have executes : execute prepared = some packet := by simp [execute,original]
  obtain ⟨chosen,ran⟩ := ExtendedRewrite.success_of_plan plan executes
  have ranSource : AliasRoutes.lexical env (.lam body) = some chosen := ran
  have accepted : ∃ result, Impl.infer env (.lam body) = .ok result := by
    cases fast : Impl.inferFast env (.lam body) with
    | ok old => exact ⟨old,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error _ => exact ⟨chosen,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast,ranSource])⟩
  obtain ⟨result,returned⟩ := accepted
  obtain ⟨u,instanceOf,below⟩ := returned_is_principal env (.lam body) result returned target typed
  exact ⟨result,u,returned,instanceOf,below⟩

/-- For the actual cached mixed emitter, a definitive result from the same
common checker is enough at the original public lambda. Coverage produces
the finite model of the emitted rows; solver success is not an assumption
on either the prepared term or the prioritized source path. -/
theorem complete_common_mixed_planned_lambda (env : Env) (body prepared : Expr)
    (packet : Lexical.Packet (MixedMono.bodyWidth env prepared))
    (plan : ExtendedRewrite.Plan env.locals.length (.lam body) prepared)
    (emitted : (MixedMono.lexicalEmission env prepared).result = some packet)
    (ready : CommonDecides ⟨MixedMono.bodyWidth env prepared,packet.bounds,packet.body⟩)
    (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ result u, Impl.infer env (.lam body) = .ok result ∧ result.Instance u ∧ Subtype u target := by
  let s : Scheme := ⟨MixedMono.bodyWidth env prepared,packet.bounds,packet.body⟩
  have live := AliasVariables.signaturesLive env.enums env.locals
  have sized : ExtendedRewrite.Plan (env.locals.map Binding.signature).length (.lam body) prepared := by
    simpa only [List.length_map] using plan
  have moved : Typing env prepared target :=
    (ExtendedRewrite.readback env.enums _ live sized target).mp typed
  have old : MixedMono.emit env (MixedMono.bank env prepared) [] 0 prepared = some packet :=
    (MixedMono.lexicalEmission_original env prepared).symm.trans emitted
  let base : Lexical.Assignment (MixedMono.bodyWidth env prepared) := fun _ _ => .any
  have stable : MixedMono.FrameStability [] base 0 := by
    intro _ _ _ _ _ absent
    exact False.elim (List.not_mem_nil absent)
  obtain ⟨a,model,low⟩ := MixedMono.covers (MixedMono.bank env prepared)
    (MixedMono.bodyWidth env prepared) (MixedMono.bankEnough env prepared) moved
    [] [] base 0 0 packet (MixedMono.ScopeAt.base) (Nat.le_refl _) Intro.anyCompatible stable old True.intro
  have closed : packet.needs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro need used
    obtain ⟨_,impossible,_⟩ := model.needs need used
    simp at impossible
  have present : s.Instance (packet.body.subst a) :=
    ⟨a,model.compatible,fun b mem => by cases b <;> exact model.bounds _ mem,rfl⟩
  have definite := common_decides_witness s ready ⟨_,present⟩
  have ranPrepared : MixedMono.runLexical env prepared = some s := by
    simp [MixedMono.runLexical,old,closed,s,definite]
  obtain ⟨chosen,ran⟩ :=
    AliasRoutes.lexical_succeeds_of_planned_lambda env body prepared s plan ranPrepared
  have accepted : ∃ result, Impl.infer env (.lam body) = .ok result := by
    cases fast : Impl.inferFast env (.lam body) with
    | ok old => exact ⟨old,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error _ => exact ⟨chosen,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast,ran])⟩
  obtain ⟨result,returned⟩ := accepted
  obtain ⟨u,instanceOf,below⟩ := returned_is_principal env (.lam body) result returned target typed
  exact ⟨result,u,returned,instanceOf,below⟩

#print axioms complete_common_mixed_planned_lambda

end Yulang.Goal.ApplyPrincipal

namespace Yulang.Goal.ApplyPrincipal

/-- The current public entry has no incomplete recognition or solver
premise on lambdas. The available copy-and-float preparation emits a
satisfiable eligible packet, and the old earlier successes keep their
own verified principal schemes. -/
theorem complete_all_lambdas (env : Env) (body : Expr) (target : MonoTy)
    (typed : Typing env (.lam body) target) :
    ∃ s u, Impl.infer env (.lam body) = .ok s ∧ s.Instance u ∧ Subtype u target := by
  obtain ⟨packet,runs⟩ := PreparedScope.canonical_run env (.lam body) target typed
  obtain ⟨lex,returned⟩ := AliasRoutes.lexical_succeeds_of_planned_lambda env body _ packet
    (PreparedScope.canonical_plan _ _) runs
  have yes : ∃ result, Impl.infer env (.lam body) = .ok result := by
    cases fast : Impl.inferFast env (.lam body) with
    | ok old => exact ⟨old,Impl.keepBase _ _ _ (by simp [Impl.inferBase,fast])⟩
    | error _ => exact ⟨lex,Impl.keepBase _ _ _ (by simp only
        [Impl.inferBase,fast,AliasRoutes.certifiedLexical_eq,returned])⟩
  obtain ⟨s,hit⟩ := yes
  obtain ⟨w,inst,lower⟩ := returned_is_principal _ _ _ hit target typed
  exact ⟨s,w,hit,inst,lower⟩

/-- Minimal entry migration: use canonical mixed inference only where
the current public entry has no answer. Do not replace a previously
returned scheme by an equivalent but differently written one. -/
def inferWithCanonical (env : Env) (source : Expr) : Except InferError Scheme :=
  match Impl.infer env source with
  | .ok s => .ok s
  | .error _ => PreparedScope.inferCanonical env source

theorem infer_with_canonical_preserves (env : Env) (source : Expr) (s : Scheme)
    (accepted : Impl.infer env source = .ok s) : inferWithCanonical env source = .ok s := by
  simp [inferWithCanonical,accepted]

theorem infer_with_canonical_sound : Sound inferWithCanonical := by
  intro env source s actual
  cases earlier : Impl.infer env source with
  | error why => exact PreparedScope.canonical_sound _ _ _ (by simpa [inferWithCanonical,earlier] using actual)
  | ok old =>
    have eq : old = s := by simpa [inferWithCanonical,earlier] using actual
    subst old
    exact Impl.implemented_returns_are_sound _ _ _ earlier

theorem infer_with_canonical_complete : Complete inferWithCanonical := by
  intro env source target typed
  cases earlier : Impl.infer env source with
  | ok s => exact ⟨s,infer_with_canonical_preserves _ _ _ earlier⟩
  | error why =>
    obtain ⟨s,got⟩ := PreparedScope.canonical_complete env source target typed
    exact ⟨s,by simpa only [inferWithCanonical,earlier] using got⟩

theorem infer_with_canonical_principal : Principal inferWithCanonical := by
  intro env source target typed
  cases earlier : Impl.infer env source with
  | ok s =>
    obtain ⟨u,chosen,lower⟩ := returned_is_principal _ _ _ earlier target typed
    exact ⟨s,u,infer_with_canonical_preserves _ _ _ earlier,chosen,lower⟩
  | error why =>
    obtain ⟨s,u,result,chosen,lower⟩ := PreparedScope.canonical_principal env source target typed
    exact ⟨s,u,by simpa only [inferWithCanonical,earlier] using result,chosen,lower⟩

#print axioms complete_all_lambdas
#print axioms inferWithCanonical
#print axioms infer_with_canonical_preserves
#print axioms infer_with_canonical_sound
#print axioms infer_with_canonical_complete
#print axioms infer_with_canonical_principal

end Yulang.Goal.ApplyPrincipal
