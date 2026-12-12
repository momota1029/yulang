import Goal.AliasRoutes
import Goal.ClosedCaseAttach
import Goal.ClosedCaseJoin
import Goal.BoundedValueLet
import Goal.SharedMono
import Goal.SingleCase
import Goal.DefaultCase
import Goal.BoundlessLet
import Goal.ComputedLet
import Goal.LiteralLet
import Goal.BoundedCall
import Goal.Order
import Goal.Intro
import Goal.Apply
import Goal.LexicalWitness
import Goal.MonomorphicCtor
import Goal.Records
import Goal.ClosedBounds
import Goal.SharedMonoCoverage
import Goal.IntroCorePrincipal
import Goal.LexicalCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

/-- The constructor determines the literal type; the runtime contents do not. -/
def literalTy (α : Type) : Literal → Ty α .producer
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

/-- A literal generates no unknowns and no inequalities. -/
def literalScheme (value : Literal) : Scheme :=
  ⟨0, [], literalTy (Fin 0) value⟩

/-- Run the checked source elaboration for the supported nonliteral forms. -/
def inferIntro (env : Env) (expr : Expr) : Except InferError Scheme :=
  match Intro.compile env expr with
  | some scheme => .ok scheme
  | none => .error .untypable

def applyInferred : Except InferError Scheme → Except InferError Scheme →
    Except InferError Scheme
  | .ok fn, .ok arg =>
    match Apply.solve fn arg with
    | some out => .ok out
    | none => .error .untypable
  | _, _ => .error .untypable

def inferCtor (env : Env) (family tag : Nat) : Except InferError Scheme :=
  match MonomorphicCtor.emit env family tag with
  | some scheme => .ok scheme
  | none => .error .untypable

/-- Executable inference under construction. Literals, variable lookup and
lambda introduction return schemes; application constructs an argument bound
for an available arrow and checks that its resulting scheme has an instance. -/
def inferFast (env : Env) : Expr → Except InferError Scheme
  | .lit value => .ok (literalScheme value)
  | .app fn arg => applyInferred (inferFast env fn) (inferFast env arg)
  | .ctor family tag => inferCtor env family tag
  | expr => inferIntro env expr

/-- A closed literal scheme has exactly the authored base instance. -/
theorem literal_instance_iff (value : Literal) (out : MonoTy) :
    (literalScheme value).Instance out ↔ out = literalTy Empty value := by
  constructor
  · rintro ⟨assign,_,_,eq⟩
    cases value <;> exact eq.symm
  · rintro rfl
    refine ⟨fun _ i => i.elim0,?_,?_,?_⟩
    · intro i
      exact i.elim0
    · intro b h
      cases h
    · cases value <;> rfl

/-- One literal rule, independent of the caller environment. -/
theorem literal_generated_instance (env : Env) (value : Literal) :
    Typing env (.lit value) (literalTy Empty value) := by
  cases value <;> exact LocalTyping.lit

/-- The actual literal return is inhabited, and every one of its instances
satisfies the unchanged source judgement. -/
theorem literal_return_is_checked (env : Env) (value : Literal) :
    inferFast env (.lit value) = .ok (literalScheme value) ∧
      (∃ ty, (literalScheme value).Instance ty) ∧
      ∀ ty, (literalScheme value).Instance ty → Typing env (.lit value) ty := by
  refine ⟨rfl,⟨_,(literal_instance_iff value _).mpr rfl⟩,?_⟩
  intro ty got
  rw [(literal_instance_iff value ty).mp got]
  exact literal_generated_instance env value


private def literalLower : (expr : Expr) → {p : Polarity} → Ty Empty p → Prop
  | .lit l, .producer, t => Subtype (literalTy Empty l) t
  | _, _, _ => True

private theorem literal_lower_in_derivation {enums : List EnumDecl} {ctx : List Binding}
    {expr : Expr} {p : Polarity} {t : Ty Empty p} (h : LocalTyping enums ctx expr t) :
    literalLower expr t := by
  apply LocalTyping.rec (motive_1 := fun _ e {_} u _ => literalLower e u)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  · intro ctx value
    cases value <;> exact Order.subtype_refl _
  · intro ctx expr src dst prior sub ih
    cases expr <;> try exact True.intro
    exact Order.subtype_trans ih sub
  · intro ctx expr src dst prior sub ih
    cases expr <;> exact True.intro

/-- The literal result is the base type beneath every declaratively
typed producer result, with the original all-cast-table order. -/
theorem literal_principal_instance (env : Env) (value : Literal) (out : MonoTy)
    (typed : Typing env (.lit value) out) :
    (literalScheme value).Instance (literalTy Empty value) ∧
      Subtype (literalTy Empty value) out :=
  ⟨(literal_instance_iff value _).mpr rfl, literal_lower_in_derivation typed⟩


theorem inferIntro_sound : Sound inferIntro := by
  intro env expr scheme actual
  unfold inferIntro at actual
  cases h : Intro.compile env expr with
  | none => simp [h] at actual
  | some result =>
    simp [h] at actual
    subst scheme
    exact Intro.compile_returns env expr result h

/-- Any successful result of the current executable entry is inhabited, and
all of its instances satisfy the unchanged declarative judgment. This is not
completeness of the partial implementation. -/
theorem fast_returns_are_sound : Sound inferFast := by
  intro env expr
  apply Expr.rec (motive_1 := fun e =>
    ∀ scheme, inferFast env e = .ok scheme →
      (∃ ty, scheme.Instance ty) ∧ ∀ ty, scheme.Instance ty → Typing env e ty)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; exact inferIntro_sound env _ _ (by assumption))
  case lit =>
    intro v scheme actual
    change Except.ok (literalScheme v) = Except.ok scheme at actual
    cases actual
    exact (literal_return_is_checked env v).2
  case ctor =>
    intro family tag scheme actual
    cases found : MonomorphicCtor.emit env family tag with
    | none => simp [inferFast,inferCtor,found] at actual
    | some ctorScheme =>
      simp [inferFast,inferCtor,found] at actual
      subst scheme
      exact MonomorphicCtor.emit_sound env family tag ctorScheme found
  case app =>
    intro ef ea ifn iarg scheme actual
    cases hf : inferFast env ef with
    | error error => simp [inferFast, hf, applyInferred] at actual
    | ok fn =>
      cases ha : inferFast env ea with
      | error error => simp [inferFast, hf, ha, applyInferred] at actual
      | ok arg =>
        cases h : Apply.solve fn arg with
        | none => simp [inferFast, hf, ha, applyInferred, h] at actual
        | some out =>
          simp [inferFast, hf, ha, applyInferred, h] at actual
          subst scheme
          exact Apply.solve_sound env ef ea fn arg out (ifn fn hf).2 (iarg arg ha).2 h

/-- The fixed public entry: use the already checked fast inference cases,
then try the source-generated lexical packet with a validated finite witness.
Both branches return a whole scheme, never just the proposed model. -/
def inferBase (env : Env) (expr : Expr) : Except InferError Scheme :=
  match inferFast env expr with
  | .ok result => .ok result
  | .error _ =>
    match AliasRoutes.certifiedLexical env expr with
    | some scheme => .ok scheme
    | none => .error .untypable

theorem base_returns_are_sound : Sound inferBase := by
  intro env expr scheme actual
  unfold inferBase at actual
  cases fast : inferFast env expr with
  | ok result =>
    simp [fast] at actual
    subst scheme
    exact fast_returns_are_sound env expr result fast
  | error why =>
    cases lex : AliasRoutes.lexical env expr with
    | none => simp [fast,lex] at actual
    | some result =>
      simp [fast,lex] at actual
      subst scheme
      exact AliasRoutes.lexical_sound env expr result lex

theorem base_complete_on_constructor (env : Env) (family tag : Nat) (out : MonoTy)
    (typed : Typing env (.ctor family tag) out) :
    ∃ scheme, inferBase env (.ctor family tag) = .ok scheme := by
  obtain ⟨s,declared⟩ := MonomorphicCtor.emit_complete env family tag out typed
  exact ⟨s,by simp [inferBase,inferFast,inferCtor,declared]⟩


def select (label : Nat) : Except InferError Scheme → Except InferError Scheme
  | .error e => .error e
  | .ok source => match Records.project source label with
    | some scheme => .ok scheme
    | none =>
      let packet := Records.bounded source label
      if LexicalWitness.hasWitness packet then .ok packet else .error .untypable

def wrapFields : Except InferError Records.Packet → Except InferError Scheme
  | .error e => .error e
  | .ok result => .ok result.scheme

def addField (label : Nat) : Except InferError Scheme → Except InferError Records.Packet →
    Except InferError Records.Packet
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok value, .ok rest => .ok (Records.extend label value rest)


/-- Same compositional packet as the fast path; inherited bounds are checked
by the constructive witness passes when the all-any assignment does not work. -/
def guidedApplication (fn arg : Scheme) : Option Scheme :=
  match fn.body with
  | .arrow input output =>
    let packet := Apply.packet fn arg input output
    if LexicalWitness.hasWitness packet then some packet else none
  | _ => none

def recoveredApplication (fn arg : Scheme) : Option Scheme :=
  match Apply.solve fn arg with
  | some packet => some packet
  | none =>
    match guidedApplication fn arg with
    | some packet => some packet
    | none =>
      let packet := BoundedCall.packet fn arg
      if LexicalWitness.hasWitness packet then some packet else none

def applyRecovered : Except InferError Scheme → Except InferError Scheme → Except InferError Scheme
  | .ok fn, .ok arg =>
    match recoveredApplication fn arg with
    | some packet => .ok packet
    | none => .error .untypable
  | _, _ => .error .untypable

theorem guided_shape (fn arg packet : Scheme) (actual : guidedApplication fn arg = some packet) :
    ∃ input output, fn.body = .arrow input output ∧
      packet = Apply.packet fn arg input output ∧ LexicalWitness.hasWitness packet = true := by
  unfold guidedApplication at actual
  split at actual
  · rename_i input output shaped
    dsimp only at actual
    split at actual
    · rename_i checked
      cases actual
      exact ⟨input,output,shaped,rfl,checked⟩
    · contradiction
  · contradiction

theorem recoveredApplication_sound (env : Env) (ef ea : Expr) (fn arg packet : Scheme)
    (fSound : ∀ t, fn.Instance t → Typing env ef t)
    (aSound : ∀ t, arg.Instance t → Typing env ea t)
    (actual : recoveredApplication fn arg = some packet) :
    (∃ t, packet.Instance t) ∧ ∀ t, packet.Instance t → Typing env (.app ef ea) t := by
  unfold recoveredApplication at actual
  cases fast : Apply.solve fn arg with
  | some first =>
    simp [fast] at actual
    subst packet
    exact Apply.solve_sound env ef ea fn arg first fSound aSound fast
  | none =>
    cases guided : guidedApplication fn arg with
    | some result =>
      simp [fast,guided] at actual
      subst packet
      obtain ⟨input,output,shaped,rfl,checked⟩ := guided_shape fn arg result guided
      exact ⟨LexicalWitness.witnessed _ checked,
        Apply.checked_packet env ef ea fn arg input output shaped fSound aSound⟩
    | none =>
      by_cases valid : LexicalWitness.hasWitness (BoundedCall.packet fn arg) = true
      · simp [fast,guided,valid] at actual
        subst packet
        exact ⟨LexicalWitness.witnessed _ valid,fun t typed =>
          BoundedCall.sound env ef ea fn arg t fSound aSound typed⟩
      · simp [fast,guided,valid] at actual

def finishShared (env : Env) (result : Scheme) (body : Expr) : Except InferError Scheme :=
  match AliasRoutes.shared env result body with
  | none => .error .untypable
  | some scheme => .ok scheme

def finishBoundedValue (env : Env) (result : Scheme) (body : Expr) : Except InferError Scheme :=
  match AliasRoutes.bounded env result body with
  | none => .error .untypable
  | some chosen => .ok chosen

def enumBoundary : List (Pattern × Expr) → Bool
  | [(.wildcard,_)] | [(.bind,_)] => false
  | _ => true

def enumSymbolic (env : Env) (arms : List (Pattern × Expr)) (source : Scheme)
    (compile : Nat → Except InferError Scheme) : Except InferError Scheme :=
  match ClosedCase.firstFamily arms with
  | none => .error .untypable
  | some family =>
    if ClosedCase.header env family arms then
      match compile family with
      | .error why => .error why
      | .ok cases =>
        match ClosedCase.tryAttach family cases source with
        | none => .error .untypable
        | some checked => .ok checked
    else .error .untypable

theorem enumSymbolic_shape (env : Env) (arms : List (Pattern × Expr)) (source : Scheme)
    (compile : Nat → Except InferError Scheme) (result : Scheme)
    (found : enumSymbolic env arms source compile = .ok result) :
    ∃ family cases, ClosedCase.header env family arms = true ∧ compile family = .ok cases ∧
      ClosedCase.tryAttach family cases source = some result := by
  unfold enumSymbolic at found
  cases family : ClosedCase.firstFamily arms with
  | none => simp [family] at found
  | some id =>
    by_cases okay : ClosedCase.header env id arms = true
    · cases current : compile id with
      | error why => simp [family,okay,current] at found
      | ok picked =>
        cases attached : ClosedCase.tryAttach id picked source with
        | none => simp [family,okay,current,attached] at found
        | some good =>
          simp [family,okay,current,attached] at found
          subst result
          exact ⟨id,picked,okay,current,attached⟩
    · simp [family,okay] at found

theorem not_default_only_if_tagged (env : Env) (family : Nat) (arms : List (Pattern × Expr))
    (tagged : ClosedCase.header env family arms = true) :
    DefaultCase.nonemptyWildcards arms = false := by
  cases ready : DefaultCase.nonemptyWildcards arms
  · rfl
  · have all := DefaultCase.nonemptyWildcards_all ready
    obtain ⟨arm,inArms,tag⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp tagged).1
    rw [DefaultCase.wildcard_of_member all arm inArms] at tag
    cases tag

def enumRoute (env : Env) (arms : List (Pattern × Expr))
    (source : Except InferError Scheme) (compileArms : Nat → Except InferError Scheme) :
    Except InferError Scheme :=
  match source with
  | .error failure => .error failure
  | .ok source =>
    if DefaultCase.nonemptyWildcards arms then compileArms 0
    else
      match source.body with
      | .nominal family =>
        if ClosedCase.header env family arms then compileArms family else .error .untypable
      | _ => enumSymbolic env arms source compileArms

mutual
  /-- The public entry extends the old verified fragment with recursive record
  construction and first-visible-field selection. Unhandled syntax still
  fails rather than returning an unchecked scheme. -/
  def inferLegacy (env : Env) (expr : Expr) : Except InferError Scheme :=
    match inferBase env expr with
    | .ok scheme => .ok scheme
    | .error e =>
      match expr with
      | .record fields => wrapFields (inferFields env fields)
      | .field source label => select label (inferLegacy env source)
      | .app fn arg => applyRecovered (inferLegacy env fn) (inferLegacy env arg)
      | .letE rhs body =>
        match inferLegacy env rhs with
        | .error why => .error why
        | .ok result =>
          if rhs.isValue then
            match BoundlessLet.fromScheme result with
            | none => finishBoundedValue env result body
            | some sig => inferLegacy (BoundlessLet.extend env sig) body
          else
            match ComputedLet.read result.body with
            | none => finishShared env result body
            | some tag => inferLegacy (ComputedLet.extend env tag) body
      | .caseE source [(.wildcard,body)] =>
        match inferLegacy env source with
        | .ok _ => inferLegacy env body
        | .error why => .error why
      | .caseE source [(.bind,body)] =>
        match inferLegacy env source with
        | .error why => .error why
        | .ok result =>
          match ComputedLet.read result.body with
          | none => finishShared env result body
          | some tag => inferLegacy (ComputedLet.extend env tag) body
      | .caseE source arms =>
        enumRoute env arms (inferLegacy env source) (fun family => inferEnumArms env family arms)
      | _ => .error e
  termination_by sizeOf expr
  decreasing_by all_goals simp_wf <;> omega

  def inferFields (env : Env) : List (Nat × Expr) → Except InferError Records.Packet
    | [] => .ok Records.empty
    | (label, expr) :: tail => addField label (inferLegacy env expr) (inferFields env tail)
  termination_by fields => sizeOf fields
  decreasing_by all_goals simp_wf <;> omega

  def inferEnumArms (env : Env) (family : Nat) : List (Pattern × Expr) → Except InferError Scheme
    | [] => .ok ClosedCase.initial
    | (pat,body)::tail =>
      match ClosedCase.plan env family pat with
      | none => .error .untypable
      | some codes =>
        match inferLegacy (ClosedCase.extend env codes) body with
        | .error failure => .error failure
        | .ok head =>
          match inferEnumArms env family tail with
          | .error failure => .error failure
          | .ok rest => .ok (ClosedCase.join head rest)
  termination_by arms => sizeOf arms
  decreasing_by all_goals simp_wf <;> omega

end

def GoodResult (env : Env) (e : Expr) : Prop :=
  ∀ scheme, inferLegacy env e = .ok scheme →
    (∃ ty, scheme.Instance ty) ∧ ∀ ty, scheme.Instance ty → Typing env e ty

def GoodRecord (env : Env) (fields : List (Nat × Expr)) : Prop :=
  ∀ r, inferFields env fields = .ok r →
    (∃ types, r.scheme.Instance (.record types)) ∧
      ∀ types, r.scheme.Instance (.record types) →
        FieldsTyping env.enums (env.locals.map Binding.signature) fields types

private theorem assembles {env : Env} {label : Nat} {expr : Expr} {tail : List (Nat × Expr)}
    (valueRule : GoodResult env expr) (tailRule : GoodRecord env tail) :
    GoodRecord env ((label,expr)::tail) := by
  intro out actual
  cases v : inferLegacy env expr with
  | error why => simp [inferFields,addField,v] at actual
  | ok value =>
    cases p : inferFields env tail with
    | error why => simp [inferFields,addField,v,p] at actual
    | ok rest =>
      simp [inferFields,addField,v,p] at actual
      subst out
      have valueOK := valueRule value v
      have restOK := tailRule rest p
      constructor
      · obtain ⟨head,h⟩ := valueOK.1
        obtain ⟨tailType,t⟩ := restOK.1
        exact ⟨.cons label head tailType,Records.extend_pack label value rest head tailType h t⟩
      · intro fields selected
        obtain ⟨head,tailType,h,t,eq⟩ := Records.extend_unpack label value rest (.record fields) selected
        cases eq
        exact FieldsTyping.cons (valueOK.2 head h) (restOK.2 tailType t)

def extensionBoundary : Expr → Bool
  | .record _ | .field _ _ | .app _ _ | .letE _ _ | .caseE _ _ => true
  | _ => false

theorem outsideExtension_eq (env : Env) (e : Expr) (ordinary : extensionBoundary e = false) :
    inferLegacy env e = inferBase env e := by
  rw [inferLegacy.eq_1]
  cases found : inferBase env e with
  | ok result => rfl
  | error why => cases e <;> simp_all [extensionBoundary]

theorem infer_computed_let (env : Env) (rhs body : Expr) (computed : rhs.isValue = false) :
    inferLegacy env (.letE rhs body) =
      match inferLegacy env rhs with
      | .error why => .error why
      | .ok result =>
        match ComputedLet.read result.body with
        | none => finishShared env result body
        | some tag => inferLegacy (ComputedLet.extend env tag) body := by
  rw [inferLegacy.eq_1, show inferBase env (.letE rhs body) = .error .untypable from rfl]
  cases src : inferLegacy env rhs <;> simp [src,computed]

theorem infer_value_let (env : Env) (rhs body : Expr) (value : rhs.isValue = true) :
    inferLegacy env (.letE rhs body) =
      match inferLegacy env rhs with
      | .error why => .error why
      | .ok result =>
        match BoundlessLet.fromScheme result with
        | none => finishBoundedValue env result body
        | some sig => inferLegacy (BoundlessLet.extend env sig) body := by
  rw [inferLegacy.eq_1, show inferBase env (.letE rhs body) = .error .untypable from rfl]
  cases src : inferLegacy env rhs <;> simp [src,value]

theorem infer_literal_let (env : Env) (value : Literal) (body : Expr) :
    inferLegacy env (.letE (.lit value) body) = inferLegacy (LiteralLet.extend env value) body := by
  have typed : inferLegacy env (.lit value) = .ok (literalScheme value) := by rw [inferLegacy.eq_1]; rfl
  rw [infer_value_let _ _ _ rfl,typed]
  cases value <;> rfl

theorem infer_wildcard_case (env : Env) (source body : Expr) :
    inferLegacy env (.caseE source [(.wildcard,body)]) =
      match inferLegacy env source with
      | .ok _ => inferLegacy env body
      | .error why => .error why := by
  rw [inferLegacy.eq_1,show inferBase env (.caseE source [(.wildcard,body)]) = .error .untypable from rfl]

theorem infer_bind_case (env : Env) (source body : Expr) :
    inferLegacy env (.caseE source [(.bind,body)]) =
      match inferLegacy env source with
      | .error why => .error why
      | .ok result =>
        match ComputedLet.read result.body with
        | none => finishShared env result body
        | some tag => inferLegacy (ComputedLet.extend env tag) body := by
  rw [inferLegacy.eq_1,show inferBase env (.caseE source [(.bind,body)]) = .error .untypable from rfl]

theorem base_tagged_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (tagged : (MixedMono.firstFamily arms).isSome = true) :
    inferBase env (.caseE source arms) = .error .untypable := by
  have fast : inferFast env (.caseE source arms) = .error .untypable := rfl
  simp [inferBase,fast,AliasRoutes.lexical_tagged_none env source arms tagged]

theorem infer_enum_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (enumPath : enumBoundary arms = true)
    (fallback : inferBase env (.caseE source arms) = .error .untypable) :
    inferLegacy env (.caseE source arms) =
      enumRoute env arms (inferLegacy env source) (fun family => inferEnumArms env family arms) := by
  rw [inferLegacy.eq_1, fallback]
  cases arms with
  | nil => rfl
  | cons first rest =>
    rcases first with ⟨pat,body⟩
    cases rest with
    | nil =>
      cases pat <;> first | rfl | simp [enumBoundary] at enumPath
    | cons next tail =>
      rcases next with ⟨nextPat,nextBody⟩
      cases pat <;> rfl

theorem inferEnumArms_sound (env : Env) (family : Nat) (arms : List (Pattern × Expr))
    (verified : ∀ arm ∈ arms, ∀ localEnv, GoodResult localEnv arm.2)
    (out : Scheme) (returned : inferEnumArms env family arms = .ok out) :
    ClosedCase.GoodArms env family arms out := by
  induction arms generalizing out with
  | nil =>
    simp [inferEnumArms] at returned
    subst out
    exact ClosedCase.empty_sound env family
  | cons first tail ih =>
    rcases first with ⟨pat,body⟩
    rw [inferEnumArms] at returned
    cases planned : ClosedCase.plan env family pat with
    | none => simp [planned] at returned
    | some codes =>
      cases firstBuilt : inferLegacy (ClosedCase.extend env codes) body with
      | error why => simp [planned,firstBuilt] at returned
      | ok first =>
        cases following : inferEnumArms env family tail with
        | error why => simp [planned,firstBuilt,following] at returned
        | ok rest =>
          simp [planned,firstBuilt,following] at returned
          subst out
          exact ClosedCase.join_sound env family pat body codes planned tail first rest
            (verified (pat,body) List.mem_cons_self (ClosedCase.extend env codes) first firstBuilt)
            (ih (fun item used => verified item (List.mem_cons_of_mem _ used)) rest following)

theorem enumSymbolic_sound (env : Env) (src : Expr) (arms : List (Pattern × Expr)) (source : Scheme)
    (srcSound : ∀ t, source.Instance t → Typing env src t)
    (verified : ∀ arm ∈ arms, ∀ localEnv, GoodResult localEnv arm.2)
    (scheme : Scheme)
    (returned : enumSymbolic env arms source (fun family => inferEnumArms env family arms) = .ok scheme) :
    (∃ t, scheme.Instance t) ∧ ∀ t, scheme.Instance t → Typing env (.caseE src arms) t := by
  obtain ⟨family,cases,h,armsFound,candidate⟩ := enumSymbolic_shape _ _ _ _ _ returned
  obtain ⟨rfl,witness⟩ := ClosedCase.tryAttach_shape _ _ _ _ candidate
  have typedArms := inferEnumArms_sound env family arms verified cases armsFound
  refine ⟨LexicalWitness.witnessed _ witness,?_⟩
  intro t inst
  obtain ⟨which,u,sourceInst,nominal⟩ := ClosedCase.attach_unpack family cases source t inst
  exact ClosedCase.typingOfArms env src family arms t h
    (LocalTyping.subsume (srcSound u sourceInst) nominal) (typedArms.2 t which)

theorem enumRoute_sound (env : Env) (src : Expr) (arms : List (Pattern × Expr))
    (scrutinee : GoodResult env src)
    (verified : ∀ arm ∈ arms, ∀ localEnv, GoodResult localEnv arm.2)
    (scheme : Scheme)
    (returned : enumRoute env arms (inferLegacy env src) (fun family => inferEnumArms env family arms) = .ok scheme) :
    (∃ t, scheme.Instance t) ∧ ∀ t, scheme.Instance t → Typing env (.caseE src arms) t := by
  unfold enumRoute at returned
  cases srcHit : inferLegacy env src with
  | error why => simp [srcHit] at returned
  | ok result =>
    by_cases defaults : DefaultCase.nonemptyWildcards arms = true
    · have ran : inferEnumArms env 0 arms = .ok scheme := by simpa [srcHit,defaults] using returned
      have armTypes := inferEnumArms_sound env 0 arms verified scheme ran
      have sourceTypes := scrutinee result srcHit
      obtain ⟨input,member⟩ := sourceTypes.1
      exact ⟨armTypes.1,fun t inst =>
        DefaultCase.wildcard_case_of_retargeted_arms defaults (sourceTypes.2 input member) (armTypes.2 t inst)⟩
    ·
      cases headed : result.body with
      | nominal family =>
        by_cases fits : ClosedCase.header env family arms = true
        · simp [srcHit,defaults,headed,fits] at returned
          have armTypes := inferEnumArms_sound env family arms verified scheme returned
          have sourceTypes := scrutinee result srcHit
          obtain ⟨t,instanceAt⟩ := sourceTypes.1
          have tEq : t = .nominal family := by
            obtain ⟨a,_,_,eq⟩ := instanceAt
            rw [headed] at eq
            exact eq.symm
          have plain := sourceTypes.2 t instanceAt
          rw [tEq] at plain
          exact ⟨armTypes.1,fun t inst => ClosedCase.typingOfArms env src family arms t fits plain
            (armTypes.2 t inst)⟩
        · simp [srcHit,defaults,headed,fits] at returned
      | _ =>
        simp [srcHit,defaults,headed] at returned
        exact enumSymbolic_sound env src arms result (scrutinee result srcHit).2 verified scheme returned

private theorem ordinarySound (env : Env) (e : Expr) (ordinary : extensionBoundary e = false) :
    GoodResult env e := by
  intro scheme got
  rw [outsideExtension_eq env e ordinary] at got
  exact base_returns_are_sound env e scheme got

theorem legacy_returns_are_sound : Sound inferLegacy := by
  intro env expr
  revert env
  apply Expr.rec
    (motive_1 := fun term => ∀ env, GoodResult env term)
    (motive_2 := fun fields => ∀ env, GoodRecord env fields)
    (motive_3 := fun arms => ∀ arm ∈ arms, ∀ env, GoodResult env arm.2)
    (motive_4 := fun pair => ∀ env, GoodResult env pair.2)
    (motive_5 := fun arm => ∀ env, GoodResult env arm.2)
    (t := expr)
  all_goals try (intros; exact True.intro)
  case record =>
    intro fields ih env scheme actual
    cases baseline : inferBase env (.record fields) with
    | ok first =>
      simp [inferLegacy.eq_1,baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases recResult : inferFields env fields with
      | error e => simp [inferLegacy.eq_1,baseline,recResult,wrapFields] at actual
      | ok pack =>
        simp [inferLegacy.eq_1,baseline,recResult,wrapFields] at actual
        subst scheme
        have both := ih env pack recResult
        constructor
        · obtain ⟨fields, model⟩ := both.1
          exact ⟨.record fields,model⟩
        · intro ty model
          obtain ⟨row,eq⟩ := Records.packet_shape pack ty model
          subst ty
          exact LocalTyping.record (both.2 row model)
  case field =>
    intro source label ih env scheme actual
    rw [inferLegacy.eq_1] at actual
    cases baseline : inferBase env (.field source label) with
    | ok first =>
      simp [baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases input : inferLegacy env source with
      | error e => simp [baseline,input,select] at actual
      | ok found =>
        cases read : Records.project found label with
        | none =>
          by_cases valid : LexicalWitness.hasWitness (Records.bounded found label) = true
          · simp [baseline,input,select,read,valid] at actual
            subst scheme
            exact ⟨LexicalWitness.witnessed _ valid,fun type inst =>
              Records.bounded_sound env source found label type (ih env found input).2 inst⟩
          · simp [baseline,input,select,read,valid] at actual
        | some result =>
          simp [baseline,input,select,read] at actual
          subst scheme
          exact Records.project_sound env source label found result read (ih env found input).1 (ih env found input).2
  case app =>
    intro fn arg fOK aOK env scheme actual
    rw [inferLegacy.eq_1] at actual
    cases baseline : inferBase env (.app fn arg) with
    | ok previous =>
      simp [baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases fHit : inferLegacy env fn with
      | error e => simp [baseline,fHit,applyRecovered] at actual
      | ok fs =>
        cases aHit : inferLegacy env arg with
        | error e => simp [baseline,fHit,aHit,applyRecovered] at actual
        | ok ascheme =>
          cases solved : recoveredApplication fs ascheme with
          | none => simp [baseline,fHit,aHit,applyRecovered,solved] at actual
          | some result =>
            simp [baseline,fHit,aHit,applyRecovered,solved] at actual
            subst scheme
            exact recoveredApplication_sound env fn arg fs ascheme result
              (fOK env fs fHit).2 (aOK env ascheme aHit).2 solved
  case nil =>
    intro env packet actual
    simp [inferFields] at actual
    subst packet
    refine ⟨⟨.nil,Records.empty_has_model⟩,?_⟩
    intro fields model
    have same := Records.empty_model_eq (.record fields) model
    cases same
    exact FieldsTyping.nil
  case cons =>
    intro pair tail pairIH tailIH env
    rcases pair with ⟨label,expr⟩
    exact assembles (pairIH env) (tailIH env)
  case mk =>
    intro label e ih
    exact ih
  case var => intro i env; exact ordinarySound env (.var i) rfl
  case lit => intro value env; exact ordinarySound env (.lit value) rfl
  case lam => intro body _ env; exact ordinarySound env (.lam body) rfl
  case letE =>
    intro rhs body rhsIH ih env
    by_cases computed : rhs.isValue = false
    · intro out hit
      rw [infer_computed_let env rhs body computed] at hit
      cases entered : inferLegacy env rhs with
      | error why => simp [entered] at hit
      | ok result =>
        cases resolved : ComputedLet.read result.body with
        | none =>
          cases ready : AliasRoutes.shared env result body with
          | none => simp [entered,resolved,finishShared,ready] at hit
          | some picked =>
            simp [entered,resolved,finishShared,ready] at hit
            subst out
            have both := AliasRoutes.shared_sound env result body picked ready
            exact ⟨both.1,fun t inst => by
              obtain ⟨u,source,typed⟩ := both.2 t inst
              exact LocalTyping.letMono ((rhsIH env result entered).2 u source) typed⟩
        | some tag =>
          simp [entered,resolved] at hit
          have good := ih (ComputedLet.extend env tag) out hit
          have src := rhsIH env result entered
          obtain ⟨t,inst⟩ := src.1
          have same := ComputedLet.scheme_result resolved inst
          refine ⟨good.1,?_⟩
          intro target output
          have typed := src.2 t inst
          rw [same] at typed
          exact LocalTyping.letMono typed (ComputedLet.reopenScope (good.2 target output))
    · have value : rhs.isValue = true := by cases h : rhs.isValue <;> simp_all
      intro out hit
      rw [infer_value_let _ _ _ value] at hit
      cases entered : inferLegacy env rhs with
      | error why => simp [entered] at hit
      | ok result =>
        cases resolved : BoundlessLet.fromScheme result with
        | none =>
          cases checked : AliasRoutes.bounded env result body with
          | none => simp [entered,resolved,finishBoundedValue,checked] at hit
          | some picked =>
            simp [entered,resolved,finishBoundedValue,checked] at hit
            subst out
            have rhsGood := rhsIH env result entered
            obtain ⟨u,realU⟩ := rhsGood.1
            have part := AliasRoutes.bounded_sound env rhs body result picked checked rhsGood.2 ⟨u,rhsGood.2 u realU⟩
            exact ⟨part.1,fun t inst => LocalTyping.letValue value (rhsGood.2 u realU) (part.2 t inst)⟩
        | some sig =>
          simp [entered,resolved] at hit
          have good := ih (BoundlessLet.extend env sig) out hit
          have src := rhsIH env result entered
          refine ⟨good.1,?_⟩
          intro target inst
          exact BoundlessLet.rebind_sound env rhs body sig target value
            (let ⟨t,model⟩ := src.1; ⟨t,src.2 t model⟩)
            (fun t model => src.2 t ((BoundlessLet.same_instances result sig resolved t).mp model))
            (good.2 target inst)
  case ctor => intro f t env; exact ordinarySound env (.ctor f t) rfl
  case nil =>
    simp
  case cons =>
    intro arm rest armIH restIH current mem env
    rcases List.mem_cons.mp mem with rfl | later
    · exact armIH env
    · exact restIH current later env
  case mk =>
    intro pat body ih; exact ih
  case caseE =>
    intro source arms sourceIH armsIH env scheme got
    cases arms with
    | nil =>
      rw [infer_enum_case _ _ _ rfl rfl] at got
      exact enumRoute_sound env source [] (sourceIH env) armsIH scheme got
    | cons arm rest =>
      rcases arm with ⟨pat,body⟩
      cases rest with
      | cons next tail =>
        rcases next with ⟨nextPat,nextBody⟩
        cases base : inferBase env (.caseE source ((pat,body)::(nextPat,nextBody)::tail)) with
        | ok landed =>
          rw [inferLegacy.eq_1,base] at got
          cases got
          exact base_returns_are_sound env _ _ base
        | error why =>
          have whyEq : why = .untypable := by
            cases why <;> first | rfl | simp [inferBase,inferFast] at base
          subst why
          cases pat <;> (rw [infer_enum_case _ _ _ rfl base] at got
                         exact enumRoute_sound env source _ (sourceIH env) armsIH scheme got)
      | nil =>
        cases pat with
        | ctor family tag arity =>
          rw [infer_enum_case _ _ _ rfl rfl] at got
          exact enumRoute_sound env source _ (sourceIH env) armsIH scheme got
        | wildcard =>
          rw [infer_wildcard_case] at got
          cases entered : inferLegacy env source with
          | error why => simp [entered] at got
          | ok result =>
            simp [entered] at got
            have ready := armsIH (.wildcard,body) List.mem_cons_self env scheme got
            have lhs := sourceIH env result entered
            obtain ⟨ty,choice⟩ := lhs.1
            exact ⟨ready.1,fun out inst => SingleCase.wildcard_sound env source body ty out
              (lhs.2 ty choice) (ready.2 out inst)⟩
        | bind =>
          rw [infer_bind_case] at got
          cases entered : inferLegacy env source with
          | error why => simp [entered] at got
          | ok result =>
            cases read : ComputedLet.read result.body with
            | none =>
              cases okay : AliasRoutes.shared env result body with
              | none => simp [entered,read,finishShared,okay] at got
              | some picked =>
                simp [entered,read,finishShared,okay] at got
                subst scheme
                have both := AliasRoutes.shared_sound env result body picked okay
                exact ⟨both.1,fun t inst => by
                  obtain ⟨u,sourceInst,typed⟩ := both.2 t inst
                  exact SingleCase.bind_sound env source body u t
                    ((sourceIH env result entered).2 u sourceInst) typed⟩
            | some tag =>
              simp [entered,read] at got
              have ready := armsIH (.bind,body) List.mem_cons_self
                (ComputedLet.extend env tag) scheme got
              have lhs := sourceIH env result entered
              obtain ⟨ty,selected⟩ := lhs.1
              have scrTyped := lhs.2 ty selected
              rw [ComputedLet.scheme_result read selected] at scrTyped
              exact ⟨ready.1,fun out valid =>
                SingleCase.bind_sound env source body _ out scrTyped
                  (ComputedLet.reopenScope (ready.2 out valid))⟩

/-- Previous successful source phrases keep their actual schemes. -/
theorem keepBaseLegacy (env : Env) (expr : Expr) (scheme : Scheme)
    (success : inferBase env expr = .ok scheme) :
    inferLegacy env expr = .ok scheme := by
  rw [inferLegacy.eq_1,success]

theorem complete_on_constructor (env : Env) (family tag : Nat) (out : MonoTy)
    (typed : Typing env (.ctor family tag) out) :
    ∃ scheme, inferLegacy env (.ctor family tag) = .ok scheme := by
  obtain ⟨scheme,old⟩ := base_complete_on_constructor env family tag out typed
  exact ⟨scheme,keepBaseLegacy env _ _ old⟩


theorem infer_record_eq (env : Env) (fields : List (Nat × Expr)) :
    inferLegacy env (.record fields) = wrapFields (inferFields env fields) := by
  rw [inferLegacy.eq_1, show inferBase env (.record fields) = .error .untypable from rfl]

theorem infer_field_eq (env : Env) (source : Expr) (label : Nat) :
    inferLegacy env (.field source label) = select label (inferLegacy env source) := by
  rw [inferLegacy.eq_1, show inferBase env (.field source label) = .error .untypable from rfl]

theorem infer_app_after_base_error (env : Env) (fn arg : Expr) (err : InferError)
    (failed : inferBase env (.app fn arg) = .error err) :
    inferLegacy env (.app fn arg) = applyRecovered (inferLegacy env fn) (inferLegacy env arg) := by
  rw [inferLegacy.eq_1,failed]

/-- Every written child must return a scheme. Visibility does not make any
later declaration anonymous to type checking. -/
theorem inferFields_accepts_iff (env : Env) (fields : List (Nat × Expr)) :
    (∃ r, inferFields env fields = .ok r) ↔
      ∀ field ∈ fields, ∃ scheme, inferLegacy env field.2 = .ok scheme := by
  induction fields with
  | nil => simp [inferFields]
  | cons head tail ih =>
    rcases head with ⟨label,expr⟩
    constructor
    · rintro ⟨r,got⟩
      intro query isMember
      cases headGot : inferLegacy env expr with
      | error why => simp [inferFields,addField,headGot] at got
      | ok scheme =>
        cases tailGot : inferFields env tail with
        | error why => simp [inferFields,addField,headGot,tailGot] at got
        | ok rest =>
          rcases List.mem_cons.mp isMember with rfl | later
          · exact ⟨scheme,headGot⟩
          · exact ih.mp ⟨rest,tailGot⟩ query later
    · intro each
      obtain ⟨value,headGot⟩ := each (label,expr) List.mem_cons_self
      obtain ⟨rest,tailGot⟩ := ih.mpr (fun query h => each query (List.mem_cons_of_mem _ h))
      exact ⟨Records.extend label value rest,by simp [inferFields,addField,headGot,tailGot]⟩

theorem infer_record_accepts_iff (env : Env) (fields : List (Nat × Expr)) :
    (∃ scheme, inferLegacy env (.record fields) = .ok scheme) ↔
      ∀ field ∈ fields, ∃ scheme, inferLegacy env field.2 = .ok scheme := by
  rw [infer_record_eq, ← inferFields_accepts_iff]
  cases found : inferFields env fields <;> simp [wrapFields]


end Yulang.Goal.Impl

namespace Yulang.Goal.IntroPrincipal

open Intro

theorem legacyFast_principal_on_intro (env : Env) (expr : Expr) (out : MonoTy)
    (supported : IntroForm expr) (typed : Typing env expr out) :
    ∃ result instanceType, Impl.inferFast env expr = .ok result ∧
      result.Instance instanceType ∧ Subtype instanceType out := by
  cases expr with
  | lit value =>
    exact ⟨Impl.literalScheme value, Impl.literalTy Empty value,
      rfl, Impl.literal_principal_instance env value out typed⟩
  | var i =>
    obtain ⟨result, ty, hit, h, lower⟩ := compile_principal env (.var i) out supported typed
    exact ⟨result, ty, by simp [Impl.inferFast, Impl.inferIntro, hit], h,lower⟩
  | lam e =>
    obtain ⟨result, ty, hit, h, lower⟩ := compile_principal env (.lam e) out supported typed
    exact ⟨result, ty, by simp [Impl.inferFast, Impl.inferIntro, hit], h,lower⟩
  | _ => exact False.elim supported

end Yulang.Goal.IntroPrincipal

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

theorem negativeAtRoot (env : Env) {ctx : List Binding} {expr : Expr}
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

theorem exposedCall {enums : List EnumDecl} {scope : List Binding} {expr : Expr}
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

theorem outputOfArrow {fn : Scheme} {d : Ty (Fin fn.parameters) .demand}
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
  obtain ⟨s, inst, hit, h, low⟩ := IntroPrincipal.legacyFast_principal_on_intro env e t form typed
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

def Covered (env : Env) (e : Expr) : Prop :=
  ∀ s, Impl.inferLegacy env e = .ok s →
    ∀ t, Typing env e t → ∃ actual, s.Instance actual ∧ Subtype actual t

def CoveredFields (env : Env) (fields : List (Nat × Expr)) : Prop :=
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
  cases known : Impl.inferLegacy env e with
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

theorem enumArmsCoverage (env : Env) (family : Nat) (arms : List (Pattern × Expr))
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
      cases firstBuilt : Impl.inferLegacy (ClosedCase.extend env codes) body with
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
    (scheme : Scheme) (returned : Impl.enumRoute env arms (Impl.inferLegacy env src)
      (fun family => Impl.inferEnumArms env family arms) = .ok scheme)
    (target : MonoTy) (typed : Typing env (.caseE src arms) target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  unfold Impl.enumRoute at returned
  cases source : Impl.inferLegacy env src with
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
theorem legacy_returned_is_principal (env : Env) (expr : Expr) : Covered env expr := by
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
      cases src : Impl.inferLegacy env rhs with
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
      cases src : Impl.inferLegacy env rhs with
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
              (let proof := Impl.legacy_returns_are_sound env rhs scheme src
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
          rw [Impl.inferLegacy.eq_1,base] at got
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
          cases entered : Impl.inferLegacy env src with
          | error why => simp [entered] at got
          | ok lhs =>
            simp [entered] at got
            obtain ⟨_,_,lower⟩ := SingleCase.wildcard_covers env src body target typed
            exact armsIH (.wildcard,body) List.mem_cons_self env scheme got target lower
        | bind =>
          rw [Impl.infer_bind_case] at got
          cases entered : Impl.inferLegacy env src with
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
      simp [Impl.inferLegacy.eq_1,fast] at got
      subst out
      exact returnedBase_is_principal env _ prior fast target typed
    | error why =>
      cases constructed : Impl.inferFields env fields with
      | error e => simp [Impl.inferLegacy.eq_1,fast,Impl.wrapFields,constructed] at got
      | ok result =>
        simp [Impl.inferLegacy.eq_1,fast,Impl.wrapFields,constructed] at got
        subst out
        obtain ⟨declared,fieldTyping,resultBelow⟩ := recordLower env typed
        obtain ⟨row,model,pairs⟩ := allFields env result constructed declared fieldTyping
        exact ⟨.record row,model,Order.subtype_trans (RecordOrder.covariant pairs) resultBelow⟩
  case field =>
    intro e label ih env out got target typed
    rw [Impl.inferLegacy.eq_1] at got
    cases previous : Impl.inferBase env (.field e label) with
    | ok prior =>
      simp [previous] at got
      subst out
      exact returnedBase_is_principal env _ prior previous target typed
    | error why =>
      cases record : Impl.inferLegacy env e with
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
      rw [Impl.keepBaseLegacy env _ result base] at actual
      cases actual
      exact returnedBase_is_principal env _ _ base t typed
    | error why =>
      rw [Impl.infer_app_after_base_error _ _ _ why base] at actual
      cases fHit : Impl.inferLegacy env fn with
      | error e => simp [Impl.applyRecovered,fHit] at actual
      | ok fs =>
        cases aHit : Impl.inferLegacy env arg with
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


end Yulang.Goal.ApplyPrincipal

section ExactCompatibleInference

set_option maxHeartbeats 2000000

namespace Yulang.Goal.FiniteTree
open Lowering

theorem eligible_add_accepts {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand)
    (xs : List (Bound (Fin n))) (h : eligibleBounds xs) :
    eligibleBounds (.accepts a b :: xs) := h

theorem eligible_add_subtype {n : Nat} (a b : Ty (Fin n) .producer)
    (xs : List (Bound (Fin n))) (target : simple b = true) (h : eligibleBounds xs) :
    eligibleBounds (.subtype a b :: xs) := by
  unfold eligibleBounds at *
  simpa only [List.all_cons,Bool.and_eq_true] using And.intro target h

theorem eligible_record_bounded (s : Scheme) (label : Nat) (h : eligible s = true) :
    eligible (Records.bounded s label) = true := by
  apply eligible_of_bounds
  apply eligible_add_subtype _ _ _ rfl
  exact eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ h)

theorem eligible_record_project (s out : Scheme) (label : Nat)
    (h : eligible s = true) (found : Records.project s label = some out) :
    eligible out = true := by
  obtain ⟨_,_,_,_,rfl⟩ := Records.project_shape s label out found
  exact eligible_of_bounds (eligible_bounds_of_scheme s h)

theorem eligible_application (f a : Scheme) (dom : Ty (Fin f.parameters) .demand)
    (cod : Ty (Fin f.parameters) .producer) (hf : eligible f = true) (ha : eligible a = true) :
    eligible (Apply.packet f a dom cod) = true := by
  apply eligible_of_bounds
  apply eligible_add_accepts
  exact eligible_bounds_append _ _
    (eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ hf))
    (eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ ha))

theorem eligible_bounded_application (f a : Scheme) (hf : eligible f = true) (ha : eligible a = true) :
    eligible (BoundedCall.packet f a) = true := by
  apply eligible_of_bounds
  apply eligible_add_subtype _ _ _ rfl
  apply eligible_add_accepts
  exact eligible_bounds_append _ _
    (eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ hf))
    (eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ ha))

theorem eligible_attach (family : Nat) (arms src : Scheme)
    (ha : eligible arms = true) (hs : eligible src = true) :
    eligible (ClosedCase.attached family arms src) = true :=
  eligible_of_bounds (eligible_add_accepts _ _ _ (eligible_bounds_of_scheme _ (eligible_arm_join _ _ ha hs)))

theorem record_extend_eligible (label : Nat) (s : Scheme) (rest : Records.Packet)
    (hs : eligible s = true) (hr : eligible rest.scheme = true) :
    eligible (Records.extend label s rest).scheme = true :=
  eligible_of_bounds (eligible_bounds_of_scheme (ClosedCase.join s rest.scheme) (eligible_arm_join s rest.scheme hs hr))

end Yulang.Goal.FiniteTree

namespace Yulang.Goal.Impl
open FiniteTree

/-- A successful scheme carries a syntactic guarantee about each subtype
target. No information about witness success is part of the invariant. -/
private def SchemeReady : Except InferError Scheme → Prop
  | .ok s => eligible s = true
  | .error _ => True

private def FieldsReady : Except InferError Records.Packet → Prop
  | .ok p => eligible p.scheme = true
  | .error _ => True

private theorem apply_default_ready (fn arg : Scheme) (hFn : eligible fn = true) (hArg : eligible arg = true)
    (out : Scheme) (got : Apply.solve fn arg = some out) : eligible out = true := by
  unfold Apply.solve at got
  split at got
  · rename_i dom cod _
    dsimp only at got
    split at got
    · cases got
      exact eligible_application fn arg dom cod hFn hArg
    · contradiction
  · contradiction

private theorem inferIntro_ready (env : Env) (e : Expr) : SchemeReady (inferIntro env e) := by
  cases got : Intro.compile env e with
  | none => simp [inferIntro,got,SchemeReady]
  | some s =>
    rw [inferIntro,got]
    unfold Intro.compile at got
    dsimp only at got
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp got
    subst s
    rfl
 
private theorem inferFast_ready (env : Env) (e : Expr) : SchemeReady (inferFast env e) := by
  apply Expr.rec (motive_1 := fun e => SchemeReady (inferFast env e))
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := e)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; apply inferIntro_ready)
  case lit => intro val; rfl
  case app =>
    intro f a ihf iha
    rw [inferFast]
    cases fs : inferFast env f <;> cases as : inferFast env a <;>
      simp only [fs,as,applyInferred,SchemeReady] at ihf iha ⊢
    all_goals try trivial
    rename_i fn arg
    cases got : Apply.solve fn arg with
    | none => exact trivial
    | some s => exact apply_default_ready fn arg ihf iha s got
  case ctor =>
    intro family tag
    rw [inferFast]
    cases got : MonomorphicCtor.emit env family tag with
    | none => simp [inferCtor,got,SchemeReady]
    | some s =>
      unfold inferCtor
      rw [got]
      obtain ⟨_,_,_,_,rfl⟩ := MonomorphicCtor.emit_shape env family tag s got
      rfl

private theorem inferBase_ready (env : Env) (e : Expr) : SchemeReady (inferBase env e) := by
  unfold inferBase
  split
  · rename_i s got
    simpa only [got] using inferFast_ready env e
  · split
    · rename_i s got
      exact AliasRoutes.lexical_eligible env e s got
    · exact trivial

def inferBaseUncapped (env : Env) (e : Expr) : Except InferError Scheme :=
  match inferFast env e with
  | .ok s => .ok s
  | .error _ =>
    match AliasRoutes.certifiedLexicalUncapped env e with
    | some scheme => .ok scheme
    | none => .error .untypable

theorem inferBaseUncapped_eq (env : Env) (e : Expr) :
    inferBaseUncapped env e = inferBase env e := by
  simp only [inferBaseUncapped,inferBase,AliasRoutes.certifiedLexicalUncapped_eq] <;> rfl

def selectUncapped (label : Nat) : Except InferError Scheme → Except InferError Scheme
  | .error why => .error why
  | .ok s => match Records.project s label with
    | some out => .ok out
    | none =>
      let p := Records.bounded s label
      if LexicalWitness.decideEmitted p then .ok p else .error .untypable

private theorem select_ready (label : Nat) (input : Except InferError Scheme) (ready : SchemeReady input) :
    SchemeReady (select label input) := by
  cases input with
  | error _ => exact trivial
  | ok src =>
    cases project : Records.project src label with
    | some out => simpa only [select,project,SchemeReady] using eligible_record_project src out label ready project
    | none =>
      by_cases pass : LexicalWitness.hasWitness (Records.bounded src label) = true
      · simpa only [select,project,pass,ite_true,SchemeReady] using eligible_record_bounded src label ready
      · simp [select,project,pass,SchemeReady]

private theorem selectUncapped_eq (label : Nat) (input : Except InferError Scheme) (ready : SchemeReady input) :
    selectUncapped label input = select label input := by
  cases input with
  | error _ => rfl
  | ok src =>
    cases project : Records.project src label with
    | some _ => simp [selectUncapped,select,project]
    | none =>
      simp [selectUncapped,select,project,
        LexicalWitness.decide_emitted_eq_witness _ (eligible_record_bounded src label ready)]

private theorem recovered_ready (fn arg : Scheme) (hFn : eligible fn = true) (hArg : eligible arg = true)
    (out : Scheme) (got : recoveredApplication fn arg = some out) :
    eligible out = true := by
  cases direct : Apply.solve fn arg with
  | some p =>
    have eq : p = out := by simpa [recoveredApplication,direct] using got
    subst out
    exact apply_default_ready fn arg hFn hArg p direct
  | none =>
    cases guided : guidedApplication fn arg with
    | some p =>
      have eq : p = out := by simpa [recoveredApplication,direct,guided] using got
      subst out
      obtain ⟨d,r,_,rfl,_⟩ := guided_shape _ _ _ guided
      exact eligible_application fn arg d r hFn hArg
    | none =>
      by_cases pass : LexicalWitness.hasWitness (BoundedCall.packet fn arg) = true
      · have eq : BoundedCall.packet fn arg = out := by simpa [recoveredApplication,direct,guided,pass] using got
        subst out
        exact eligible_bounded_application fn arg hFn hArg
      · simp [recoveredApplication,direct,guided,pass] at got

def guidedUncapped (fn arg : Scheme) : Option Scheme :=
  match fn.body with
  | .arrow input output =>
    let packet := Apply.packet fn arg input output
    if LexicalWitness.decideEmitted packet then some packet else none
  | _ => none

def recoveredUncapped (fn arg : Scheme) : Option Scheme :=
  match Apply.solve fn arg with
  | some packet => some packet
  | none =>
    match guidedUncapped fn arg with
    | some packet => some packet
    | none =>
      let packet := BoundedCall.packet fn arg
      if LexicalWitness.decideEmitted packet then some packet else none

private theorem recoveredUncapped_eq (f a : Scheme) (hf : eligible f = true) (ha : eligible a = true) :
    recoveredUncapped f a = recoveredApplication f a := by
  have guided : guidedUncapped f a = guidedApplication f a := by
    cases body : f.body <;> try simp [guidedUncapped,guidedApplication,body]
    case arrow d c =>
      rw [LexicalWitness.decide_emitted_eq_witness _ (eligible_application f a d c hf ha)]
  simp only [recoveredUncapped,recoveredApplication,guided,
    LexicalWitness.decide_emitted_eq_witness _ (eligible_bounded_application f a hf ha)] <;> rfl

def applyRecoveredUncapped : Except InferError Scheme → Except InferError Scheme → Except InferError Scheme
  | .ok fn, .ok arg =>
    match recoveredUncapped fn arg with
    | some packet => .ok packet
    | none => .error .untypable
  | _, _ => .error .untypable

private theorem applyRecoveredUncapped_eq (f a : Except InferError Scheme)
    (hf : SchemeReady f) (ha : SchemeReady a) :
    applyRecoveredUncapped f a = applyRecovered f a := by
  cases f <;> cases a <;> try rfl
  rename_i fn arg
  simp [applyRecoveredUncapped,applyRecovered,recoveredUncapped_eq fn arg hf ha] <;> rfl

private theorem applyRecovered_ready (f a : Except InferError Scheme)
    (hf : SchemeReady f) (ha : SchemeReady a) :
    SchemeReady (applyRecovered f a) := by
  cases f <;> cases a <;> try exact trivial
  rename_i fn arg
  cases got : recoveredApplication fn arg with
  | none => simp [applyRecovered,got,SchemeReady]
  | some s =>
    simpa only [applyRecovered,got,SchemeReady] using recovered_ready fn arg hf ha s got

def finishSharedUncapped (env : Env) (rhs : Scheme) (body : Expr) : Except InferError Scheme :=
  match AliasRoutes.sharedEligible env rhs body with
  | some s => .ok s
  | none => .error .untypable

def finishBoundedUncapped (env : Env) (rhs : Scheme) (body : Expr) : Except InferError Scheme :=
  match AliasRoutes.boundedEligible env rhs body with
  | some s => .ok s
  | none => .error .untypable

private theorem finishSharedUncapped_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : eligible rhs = true) : finishSharedUncapped env rhs body = finishShared env rhs body := by
  simp only [finishSharedUncapped,finishShared,AliasRoutes.sharedEligible_eq _ _ ready]
  cases AliasRoutes.shared env rhs body <;> rfl

private theorem finishBoundedUncapped_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : eligible rhs = true) : finishBoundedUncapped env rhs body = finishBoundedValue env rhs body := by
  simp only [finishBoundedUncapped,finishBoundedValue,AliasRoutes.boundedEligible_eq _ _ _ ready]
  cases AliasRoutes.bounded env rhs body <;> rfl

private theorem finishShared_ready (env : Env) (rhs : Scheme) (body : Expr)
    (ready : eligible rhs = true) : SchemeReady (finishShared env rhs body) := by
  unfold finishShared
  split
  · exact trivial
  · rename_i s h
    exact AliasRoutes.shared_eligible env rhs body ready s h

private theorem finishBounded_ready (env : Env) (rhs : Scheme) (body : Expr)
    (ready : eligible rhs = true) : SchemeReady (finishBoundedValue env rhs body) := by
  unfold finishBoundedValue
  split
  · exact trivial
  · rename_i s h
    exact AliasRoutes.bounded_eligible env rhs body ready s h


def attachUncapped (family : Nat) (arms source : Scheme) : Option Scheme :=
  let candidate := ClosedCase.attached family arms source
  if LexicalWitness.decideEmitted candidate then some candidate else none

private theorem attachUncapped_eq (family : Nat) (arms source : Scheme)
    (ha : eligible arms = true) (hs : eligible source = true) :
    attachUncapped family arms source = ClosedCase.tryAttach family arms source := by
  simp only [attachUncapped,ClosedCase.tryAttach,LexicalWitness.decide_emitted_eq_witness _
    (eligible_attach family arms source ha hs)]

def enumSymbolicUncapped (env : Env) (arms : List (Pattern × Expr)) (source : Scheme)
    (compile : Nat → Except InferError Scheme) : Except InferError Scheme :=
  match ClosedCase.firstFamily arms with
  | none => .error .untypable
  | some family =>
    if ClosedCase.header env family arms then
      match compile family with
      | .error why => .error why
      | .ok cases =>
        match attachUncapped family cases source with
        | none => .error .untypable
        | some checked => .ok checked
    else .error .untypable

private theorem enumSymbolicUncapped_eq (env : Env) (arms : List (Pattern × Expr)) (src : Scheme)
    (compile : Nat → Except InferError Scheme) (hSrc : eligible src = true)
    (hCompile : ∀ family, SchemeReady (compile family)) :
    enumSymbolicUncapped env arms src compile = enumSymbolic env arms src compile := by
  cases family : ClosedCase.firstFamily arms with
  | none => simp [enumSymbolicUncapped,enumSymbolic,family]
  | some f =>
    by_cases flag : ClosedCase.header env f arms = true
    · cases built : compile f with
      | error why => simp [enumSymbolicUncapped,enumSymbolic,family,flag,built]
      | ok cs =>
        have ready : eligible cs = true := by simpa only [built,SchemeReady] using hCompile f
        simp [enumSymbolicUncapped,enumSymbolic,family,flag,built,attachUncapped_eq f cs src ready hSrc] <;> rfl
    · simp [enumSymbolicUncapped,enumSymbolic,family,flag]

private theorem enumSymbolic_ready (env : Env) (arms : List (Pattern × Expr)) (src : Scheme)
    (compile : Nat → Except InferError Scheme) (hSrc : eligible src = true)
    (hCompile : ∀ family, SchemeReady (compile family)) :
    SchemeReady (enumSymbolic env arms src compile) := by
  cases got : enumSymbolic env arms src compile with
  | error => exact trivial
  | ok result =>
    obtain ⟨family,cases,_,made,packed⟩ := enumSymbolic_shape _ _ _ _ _ got
    obtain ⟨rfl,_⟩ := ClosedCase.tryAttach_shape _ _ _ _ packed
    have eligibleArms : eligible cases = true := by simpa only [made,SchemeReady] using hCompile family
    exact eligible_attach family cases src eligibleArms hSrc

def enumRouteUncapped (env : Env) (arms : List (Pattern × Expr))
    (source : Except InferError Scheme) (compileArms : Nat → Except InferError Scheme)
    : Except InferError Scheme :=
  match source with
  | .error failure => .error failure
  | .ok source =>
    if DefaultCase.nonemptyWildcards arms then compileArms 0
    else
      match source.body with
      | .nominal family =>
        if ClosedCase.header env family arms then compileArms family else .error .untypable
      | _ => enumSymbolicUncapped env arms source compileArms

private theorem enumRouteUncapped_eq (env : Env) (arms : List (Pattern × Expr))
    (source : Except InferError Scheme) (compileArms : Nat → Except InferError Scheme)
    (hSrc : SchemeReady source) (hCompile : ∀ family, SchemeReady (compileArms family)) :
    enumRouteUncapped env arms source compileArms = enumRoute env arms source compileArms := by
  cases source with
  | error => rfl
  | ok src =>
    by_cases flag : DefaultCase.nonemptyWildcards arms = true
    · simp [enumRouteUncapped,enumRoute,flag]
    · have eq := enumSymbolicUncapped_eq env arms src compileArms hSrc hCompile
      simp [enumRouteUncapped,enumRoute,flag,eq] <;> rfl

private theorem enumRoute_ready (env : Env) (arms : List (Pattern × Expr))
    (source : Except InferError Scheme) (compileArms : Nat → Except InferError Scheme)
    (hSrc : SchemeReady source) (hCompile : ∀ family, SchemeReady (compileArms family)) :
    SchemeReady (enumRoute env arms source compileArms) := by
  cases source with
  | error => exact trivial
  | ok src =>
    by_cases flag : DefaultCase.nonemptyWildcards arms = true
    · simpa [enumRoute,flag] using hCompile 0
    · have ready := enumSymbolic_ready env arms src compileArms hSrc hCompile
      cases body : src.body <;> try simpa [enumRoute,flag,body] using ready
      case nominal f =>
        by_cases head : ClosedCase.header env f arms = true
        · simpa [enumRoute,flag,body,head] using hCompile f
        · simp [enumRoute,flag,body,head,SchemeReady]

private theorem wrapFields_ready (f : Except InferError Records.Packet) (ready : FieldsReady f) :
    SchemeReady (wrapFields f) := by
  cases f
  · exact trivial
  · exact ready

private theorem addField_ready (label : Nat) (s : Except InferError Scheme)
    (fields : Except InferError Records.Packet) (hs : SchemeReady s) (hf : FieldsReady fields) :
    FieldsReady (addField label s fields) := by
  cases s <;> cases fields <;> try exact trivial
  rename_i value rest
  exact record_extend_eligible label value rest hs hf


private theorem inferLegacy_ready (env : Env) (source : Expr) :
    SchemeReady (inferLegacy env source) := by
  induction env, source using inferLegacy.induct
    (motive2 := fun e f arms => SchemeReady (inferEnumArms e f arms))
    (motive3 := fun e fields => FieldsReady (inferFields e fields))
  case case1 env e s base =>
    rw [inferLegacy.eq_1,base]
    simpa only [base] using inferBase_ready env e
  case case2 env _ fields base ih =>
    rw [inferLegacy.eq_1,base]
    exact wrapFields_ready _ ih
  case case3 env _ e label base ih =>
    rw [inferLegacy.eq_1,base]
    exact select_ready label _ ih
  case case4 env _ f a base hf ha =>
    rw [inferLegacy.eq_1,base]
    exact applyRecovered_ready _ _ hf ha
  case case5 env _ rhs body _ got base _ =>
    rw [inferLegacy.eq_1,base]
    simp [got,SchemeReady]
  case case6 env _ rhs body s got value absent base ih =>
    rw [inferLegacy.eq_1,base]
    have eligibleRhs : eligible s = true := by simpa only [got,SchemeReady] using ih
    simpa only [got,value,ite_true,absent] using finishBounded_ready env s body eligibleRhs
  case case7 env _ rhs body s got value sig found base _ ih =>
    rw [inferLegacy.eq_1,base]
    simpa only [got,value,ite_true,found] using ih
  case case8 env _ rhs body s got value absent base ih =>
    rw [inferLegacy.eq_1,base]
    have eligibleRhs : eligible s = true := by simpa only [got,SchemeReady] using ih
    simpa only [got,ite_eq_right value,absent] using finishShared_ready env s body eligibleRhs
  case case9 env _ rhs body s got value tag found base _ ih =>
    rw [inferLegacy.eq_1,base]
    simpa only [got,ite_eq_right value,found] using ih
  case case10 env _ src body _ got base _ ih =>
    rw [inferLegacy.eq_1,base]
    simpa only [got] using ih
  case case11 env _ src body _ got base _ =>
    rw [inferLegacy.eq_1,base]
    simp [got,SchemeReady]
  case case12 env _ src body _ got base _ =>
    rw [inferLegacy.eq_1,base]
    simp [got,SchemeReady]
  case case13 env _ src body s got absent base ih =>
    rw [inferLegacy.eq_1,base]
    have ok : eligible s = true := by simpa only [got,SchemeReady] using ih
    simpa only [got,absent] using finishShared_ready env s body ok
  case case14 env _ src body s got tag found base _ ih =>
    rw [inferLegacy.eq_1,base]
    simpa only [got,found] using ih
  case case15 env _ src arms notWild notBind base hSrc hArms =>
    rw [inferLegacy.eq_1,base]
    cases arms with
    | nil => exact enumRoute_ready _ _ _ _ hSrc hArms
    | cons first rest =>
      cases rest with
      | nil =>
        rcases first with ⟨pat,b⟩
        cases pat with
        | wildcard => exact False.elim (notWild b rfl)
        | bind => exact False.elim (notBind b rfl)
        | ctor f t ls => exact enumRoute_ready _ _ _ _ hSrc hArms
      | cons second tail =>
        rcases first with ⟨pat,b⟩
        cases pat <;> exact enumRoute_ready _ _ _ _ hSrc hArms
  case case16 env e _ base isNotRecord isNotField isNotApp isNotLet isNotWild isNotBind isNotCase =>
    rw [inferLegacy.eq_1,base]
    split <;> simp_all [SchemeReady]
  case case17 env family => rw [inferEnumArms.eq_1]; rfl
  case case18 env family pat body tail absent => simp [inferEnumArms,absent,SchemeReady]
  case case19 env family pat body tail codes made why got _ =>
    simp [inferEnumArms,made,got,SchemeReady]
  case case20 env family pat body tail codes made s got why more _ _ =>
    simp [inferEnumArms,made,got,more,SchemeReady]
  case case21 env family pat body tail codes made hd got tl more hHd hTl =>
    have h₁ : eligible hd = true := by simpa only [got,SchemeReady] using hHd
    have h₂ : eligible tl = true := by simpa only [more,SchemeReady] using hTl
    simpa [inferEnumArms,made,got,more,SchemeReady] using eligible_arm_join hd tl h₁ h₂
  case case22 env => rw [inferFields.eq_1]; rfl
  case case23 env label e tail hE hTail =>
    rw [inferFields.eq_2]
    exact addField_ready label _ _ hE hTail


mutual
  /-- The remaining compatibility path, with each witness check replaced
  by the exact finite-tree decision for the packet actually produced. -/
  def inferLegacyUncapped (env : Env) (expr : Expr) : Except InferError Scheme :=
    match inferBaseUncapped env expr with
    | .ok scheme => .ok scheme
    | .error e =>
      match expr with
      | .record fields => wrapFields (inferFieldsUncapped env fields)
      | .field source label => selectUncapped label (inferLegacyUncapped env source)
      | .app fn arg => applyRecoveredUncapped (inferLegacyUncapped env fn) (inferLegacyUncapped env arg)
      | .letE rhs body =>
        match inferLegacyUncapped env rhs with
        | .error why => .error why
        | .ok result =>
          if rhs.isValue then
            match BoundlessLet.fromScheme result with
            | none => finishBoundedUncapped env result body
            | some sig => inferLegacyUncapped (BoundlessLet.extend env sig) body
          else
            match ComputedLet.read result.body with
            | none => finishSharedUncapped env result body
            | some tag => inferLegacyUncapped (ComputedLet.extend env tag) body
      | .caseE source [(.wildcard,body)] =>
        match inferLegacyUncapped env source with
        | .ok _ => inferLegacyUncapped env body
        | .error why => .error why
      | .caseE source [(.bind,body)] =>
        match inferLegacyUncapped env source with
        | .error why => .error why
        | .ok result =>
          match ComputedLet.read result.body with
          | none => finishSharedUncapped env result body
          | some tag => inferLegacyUncapped (ComputedLet.extend env tag) body
      | .caseE source arms =>
        enumRouteUncapped env arms (inferLegacyUncapped env source) (fun family => inferEnumArmsUncapped env family arms)
      | _ => .error e
  termination_by sizeOf expr
  decreasing_by all_goals simp_wf <;> omega

  def inferFieldsUncapped (env : Env) : List (Nat × Expr) → Except InferError Records.Packet
    | [] => .ok Records.empty
    | (label, expr) :: tail => addField label (inferLegacyUncapped env expr) (inferFieldsUncapped env tail)
  termination_by fields => sizeOf fields
  decreasing_by all_goals simp_wf <;> omega

  def inferEnumArmsUncapped (env : Env) (family : Nat) : List (Pattern × Expr) → Except InferError Scheme
    | [] => .ok ClosedCase.initial
    | (pat,body)::tail =>
      match ClosedCase.plan env family pat with
      | none => .error .untypable
      | some codes =>
        match inferLegacyUncapped (ClosedCase.extend env codes) body with
        | .error failure => .error failure
        | .ok head =>
          match inferEnumArmsUncapped env family tail with
          | .error failure => .error failure
          | .ok rest => .ok (ClosedCase.join head rest)
  termination_by arms => sizeOf arms
  decreasing_by all_goals simp_wf <;> omega

end

private theorem inferEnumArms_ready (env : Env) (family : Nat) (arms : List (Pattern × Expr)) :
    SchemeReady (inferEnumArms env family arms) := by
  induction arms with
  | nil => rw [inferEnumArms.eq_1]; rfl
  | cons head tail ih =>
    rcases head with ⟨pat,body⟩
    cases planned : ClosedCase.plan env family pat with
    | none => simp [inferEnumArms,planned,SchemeReady]
    | some codes =>
      cases front : inferLegacy (ClosedCase.extend env codes) body with
      | error => simp [inferEnumArms,planned,front,SchemeReady]
      | ok a =>
        cases back : inferEnumArms env family tail with
        | error => simp [inferEnumArms,planned,front,back,SchemeReady]
        | ok b =>
          have ea : eligible a = true := by
            simpa only [front,SchemeReady] using inferLegacy_ready (ClosedCase.extend env codes) body
          have eb : eligible b = true := by simpa only [back,SchemeReady] using ih
          simpa [inferEnumArms,planned,front,back,SchemeReady] using eligible_arm_join a b ea eb

-- The compatibility proof compares the whole returned Scheme, not just
-- whether the two calls succeed or whether their models are equivalent.
theorem inferLegacyUncapped_eq (env : Env) (source : Expr) :
    inferLegacyUncapped env source = inferLegacy env source := by
  induction env, source using inferLegacy.induct
    (motive2 := fun e f arms => inferEnumArmsUncapped e f arms = inferEnumArms e f arms)
    (motive3 := fun e fields => inferFieldsUncapped e fields = inferFields e fields)
  case case1 env e s base =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
  case case2 env _ fields base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simp only [ih] <;> rfl
  case case3 env _ e label base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [ih] using selectUncapped_eq label _ (inferLegacy_ready env e)
  case case4 env _ f a base hf ha =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [hf,ha] using applyRecoveredUncapped_eq _ _ (inferLegacy_ready env f) (inferLegacy_ready env a)
  case case5 env _ rhs body _ got base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simp [ih,got] <;> rfl
  case case6 env _ rhs body s got value absent base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    have good : eligible s = true := by simpa only [got,SchemeReady] using inferLegacy_ready env rhs
    simpa only [ih,got,value,ite_true,absent] using finishBoundedUncapped_eq env s body good
  case case7 env _ rhs body s got value sig found base ihRhs ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [ihRhs,got,value,ite_true,found] using ih
  case case8 env _ rhs body s got value absent base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    have good : eligible s = true := by simpa only [got,SchemeReady] using inferLegacy_ready env rhs
    simpa only [ih,got,ite_eq_right value,absent] using finishSharedUncapped_eq env s body good
  case case9 env _ rhs body s got value tag found base ihRhs ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [ihRhs,got,ite_eq_right value,found] using ih
  case case10 env _ src body _ got base ihSrc ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [ihSrc,got] using ih
  case case11 env _ src body _ got base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simp [ih,got] <;> rfl
  case case12 env _ src body _ got base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simp [ih,got] <;> rfl
  case case13 env _ src body s got absent base ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    have good : eligible s = true := by simpa only [got,SchemeReady] using inferLegacy_ready env src
    simpa only [ih,got,absent] using finishSharedUncapped_eq env s body good
  case case14 env _ src body s got tag found base ihSrc ih =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    simpa only [ihSrc,got,found] using ih
  case case15 env _ src arms notWild notBind base hSrc hArms =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    have hBranches : (fun f => inferEnumArmsUncapped env f arms) = fun f => inferEnumArms env f arms :=
      funext hArms
    have route : enumRouteUncapped env arms (inferLegacyUncapped env src) (fun f => inferEnumArmsUncapped env f arms) =
        enumRoute env arms (inferLegacy env src) (fun f => inferEnumArms env f arms) := by
      rw [hSrc,hBranches]
      exact enumRouteUncapped_eq _ _ _ _ (inferLegacy_ready env src) (fun f => inferEnumArms_ready env f arms)
    cases arms with
    | nil => exact route
    | cons first rest =>
      cases rest with
      | nil =>
        rcases first with ⟨pat,b⟩
        cases pat with
        | wildcard => exact False.elim (notWild b rfl)
        | bind => exact False.elim (notBind b rfl)
        | ctor f t ls => exact route
      | cons second tail =>
        rcases first with ⟨pat,b⟩
        cases pat <;> exact route
  case case16 env e _ base isNotRecord isNotField isNotApp isNotLet isNotWild isNotBind isNotCase =>
    rw [inferLegacyUncapped.eq_1,inferLegacy.eq_1,inferBaseUncapped_eq,base]
    -- Neither eligibility nor equality ever inspects a failure on the other constructors.
    cases e <;> simp_all
  case case17 env family => rw [inferEnumArmsUncapped.eq_1,inferEnumArms.eq_1]
  case case18 env family pat body tail absent => simp [inferEnumArmsUncapped,inferEnumArms,absent] <;> rfl
  case case19 env family pat body tail codes made why got ih =>
    simp [inferEnumArmsUncapped,inferEnumArms,made,ih,got] <;> rfl
  case case20 env family pat body tail codes made s got why more ihHd ihTail =>
    simp [inferEnumArmsUncapped,inferEnumArms,made,ihHd,got,ihTail,more] <;> rfl
  case case21 env family pat body tail codes made hd got tl more ihHd ihTail =>
    simp [inferEnumArmsUncapped,inferEnumArms,made,ihHd,got,ihTail,more] <;> rfl
  case case22 env => rw [inferFieldsUncapped.eq_1,inferFields.eq_1]
  case case23 env label e tail ihE ihTail =>
    rw [inferFieldsUncapped.eq_2,inferFields.eq_2,ihE,ihTail]

#print axioms inferLegacyUncapped
#print axioms inferLegacy_ready
#print axioms inferLegacyUncapped_eq


/-- The constructive eligibility guarantee extends to the actual
uncapped compatibility return, not just to an emitter in isolation. -/
theorem inferLegacyUncapped_eligible (env : Env) (source : Expr) (out : Scheme)
    (ret : inferLegacyUncapped env source = .ok out) : FiniteTree.eligible out = true := by
  rw [inferLegacyUncapped_eq] at ret
  simpa only [ret,SchemeReady] using inferLegacy_ready env source

#print axioms inferLegacyUncapped_eligible

end Yulang.Goal.Impl

end ExactCompatibleInference
