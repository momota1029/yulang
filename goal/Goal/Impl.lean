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
  def infer (env : Env) (expr : Expr) : Except InferError Scheme :=
    match inferBase env expr with
    | .ok scheme => .ok scheme
    | .error e =>
      match expr with
      | .record fields => wrapFields (inferFields env fields)
      | .field source label => select label (infer env source)
      | .app fn arg => applyRecovered (infer env fn) (infer env arg)
      | .letE rhs body =>
        match infer env rhs with
        | .error why => .error why
        | .ok result =>
          if rhs.isValue then
            match BoundlessLet.fromScheme result with
            | none => finishBoundedValue env result body
            | some sig => infer (BoundlessLet.extend env sig) body
          else
            match ComputedLet.read result.body with
            | none => finishShared env result body
            | some tag => infer (ComputedLet.extend env tag) body
      | .caseE source [(.wildcard,body)] =>
        match infer env source with
        | .ok _ => infer env body
        | .error why => .error why
      | .caseE source [(.bind,body)] =>
        match infer env source with
        | .error why => .error why
        | .ok result =>
          match ComputedLet.read result.body with
          | none => finishShared env result body
          | some tag => infer (ComputedLet.extend env tag) body
      | .caseE source arms =>
        enumRoute env arms (infer env source) (fun family => inferEnumArms env family arms)
      | _ => .error e
  termination_by sizeOf expr
  decreasing_by all_goals simp_wf <;> omega

  def inferFields (env : Env) : List (Nat × Expr) → Except InferError Records.Packet
    | [] => .ok Records.empty
    | (label, expr) :: tail => addField label (infer env expr) (inferFields env tail)
  termination_by fields => sizeOf fields
  decreasing_by all_goals simp_wf <;> omega

  def inferEnumArms (env : Env) (family : Nat) : List (Pattern × Expr) → Except InferError Scheme
    | [] => .ok ClosedCase.initial
    | (pat,body)::tail =>
      match ClosedCase.plan env family pat with
      | none => .error .untypable
      | some codes =>
        match infer (ClosedCase.extend env codes) body with
        | .error failure => .error failure
        | .ok head =>
          match inferEnumArms env family tail with
          | .error failure => .error failure
          | .ok rest => .ok (ClosedCase.join head rest)
  termination_by arms => sizeOf arms
  decreasing_by all_goals simp_wf <;> omega

end

def GoodResult (env : Env) (e : Expr) : Prop :=
  ∀ scheme, infer env e = .ok scheme →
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
  cases v : infer env expr with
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
    infer env e = inferBase env e := by
  rw [infer.eq_1]
  cases found : inferBase env e with
  | ok result => rfl
  | error why => cases e <;> simp_all [extensionBoundary]

theorem infer_computed_let (env : Env) (rhs body : Expr) (computed : rhs.isValue = false) :
    infer env (.letE rhs body) =
      match infer env rhs with
      | .error why => .error why
      | .ok result =>
        match ComputedLet.read result.body with
        | none => finishShared env result body
        | some tag => infer (ComputedLet.extend env tag) body := by
  rw [infer.eq_1, show inferBase env (.letE rhs body) = .error .untypable from rfl]
  cases src : infer env rhs <;> simp [src,computed]

theorem infer_value_let (env : Env) (rhs body : Expr) (value : rhs.isValue = true) :
    infer env (.letE rhs body) =
      match infer env rhs with
      | .error why => .error why
      | .ok result =>
        match BoundlessLet.fromScheme result with
        | none => finishBoundedValue env result body
        | some sig => infer (BoundlessLet.extend env sig) body := by
  rw [infer.eq_1, show inferBase env (.letE rhs body) = .error .untypable from rfl]
  cases src : infer env rhs <;> simp [src,value]

theorem infer_literal_let (env : Env) (value : Literal) (body : Expr) :
    infer env (.letE (.lit value) body) = infer (LiteralLet.extend env value) body := by
  have typed : infer env (.lit value) = .ok (literalScheme value) := by rw [infer.eq_1]; rfl
  rw [infer_value_let _ _ _ rfl,typed]
  cases value <;> rfl

theorem infer_wildcard_case (env : Env) (source body : Expr) :
    infer env (.caseE source [(.wildcard,body)]) =
      match infer env source with
      | .ok _ => infer env body
      | .error why => .error why := by
  rw [infer.eq_1,show inferBase env (.caseE source [(.wildcard,body)]) = .error .untypable from rfl]

theorem infer_bind_case (env : Env) (source body : Expr) :
    infer env (.caseE source [(.bind,body)]) =
      match infer env source with
      | .error why => .error why
      | .ok result =>
        match ComputedLet.read result.body with
        | none => finishShared env result body
        | some tag => infer (ComputedLet.extend env tag) body := by
  rw [infer.eq_1,show inferBase env (.caseE source [(.bind,body)]) = .error .untypable from rfl]

theorem base_tagged_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (tagged : (MixedMono.firstFamily arms).isSome = true) :
    inferBase env (.caseE source arms) = .error .untypable := by
  have fast : inferFast env (.caseE source arms) = .error .untypable := rfl
  simp [inferBase,fast,AliasRoutes.lexical_tagged_none env source arms tagged]

theorem infer_enum_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (enumPath : enumBoundary arms = true)
    (fallback : inferBase env (.caseE source arms) = .error .untypable) :
    infer env (.caseE source arms) =
      enumRoute env arms (infer env source) (fun family => inferEnumArms env family arms) := by
  rw [infer.eq_1, fallback]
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
      cases firstBuilt : infer (ClosedCase.extend env codes) body with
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
    (returned : enumRoute env arms (infer env src) (fun family => inferEnumArms env family arms) = .ok scheme) :
    (∃ t, scheme.Instance t) ∧ ∀ t, scheme.Instance t → Typing env (.caseE src arms) t := by
  unfold enumRoute at returned
  cases srcHit : infer env src with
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

theorem implemented_returns_are_sound : Sound infer := by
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
      simp [infer.eq_1,baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases recResult : inferFields env fields with
      | error e => simp [infer.eq_1,baseline,recResult,wrapFields] at actual
      | ok pack =>
        simp [infer.eq_1,baseline,recResult,wrapFields] at actual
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
    rw [infer.eq_1] at actual
    cases baseline : inferBase env (.field source label) with
    | ok first =>
      simp [baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases input : infer env source with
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
    rw [infer.eq_1] at actual
    cases baseline : inferBase env (.app fn arg) with
    | ok previous =>
      simp [baseline] at actual
      subst scheme
      exact base_returns_are_sound env _ _ baseline
    | error why =>
      cases fHit : infer env fn with
      | error e => simp [baseline,fHit,applyRecovered] at actual
      | ok fs =>
        cases aHit : infer env arg with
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
      cases entered : infer env rhs with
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
      cases entered : infer env rhs with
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
          rw [infer.eq_1,base] at got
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
          cases entered : infer env source with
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
          cases entered : infer env source with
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
theorem keepBase (env : Env) (expr : Expr) (scheme : Scheme)
    (success : inferBase env expr = .ok scheme) :
    infer env expr = .ok scheme := by
  rw [infer.eq_1,success]

theorem complete_on_constructor (env : Env) (family tag : Nat) (out : MonoTy)
    (typed : Typing env (.ctor family tag) out) :
    ∃ scheme, infer env (.ctor family tag) = .ok scheme := by
  obtain ⟨scheme,old⟩ := base_complete_on_constructor env family tag out typed
  exact ⟨scheme,keepBase env _ _ old⟩


theorem infer_record_eq (env : Env) (fields : List (Nat × Expr)) :
    infer env (.record fields) = wrapFields (inferFields env fields) := by
  rw [infer.eq_1, show inferBase env (.record fields) = .error .untypable from rfl]

theorem infer_field_eq (env : Env) (source : Expr) (label : Nat) :
    infer env (.field source label) = select label (infer env source) := by
  rw [infer.eq_1, show inferBase env (.field source label) = .error .untypable from rfl]

theorem infer_app_after_base_error (env : Env) (fn arg : Expr) (err : InferError)
    (failed : inferBase env (.app fn arg) = .error err) :
    infer env (.app fn arg) = applyRecovered (infer env fn) (infer env arg) := by
  rw [infer.eq_1,failed]

/-- Every written child must return a scheme. Visibility does not make any
later declaration anonymous to type checking. -/
theorem inferFields_accepts_iff (env : Env) (fields : List (Nat × Expr)) :
    (∃ r, inferFields env fields = .ok r) ↔
      ∀ field ∈ fields, ∃ scheme, infer env field.2 = .ok scheme := by
  induction fields with
  | nil => simp [inferFields]
  | cons head tail ih =>
    rcases head with ⟨label,expr⟩
    constructor
    · rintro ⟨r,got⟩
      intro query isMember
      cases headGot : infer env expr with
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
    (∃ scheme, infer env (.record fields) = .ok scheme) ↔
      ∀ field ∈ fields, ∃ scheme, infer env field.2 = .ok scheme := by
  rw [infer_record_eq, ← inferFields_accepts_iff]
  cases found : inferFields env fields <;> simp [wrapFields]


end Yulang.Goal.Impl
