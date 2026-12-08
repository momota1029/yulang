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
    match LexicalWitness.run env expr with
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
    cases lex : LexicalWitness.run env expr with
    | none => simp [fast,lex] at actual
    | some result =>
      simp [fast,lex] at actual
      subst scheme
      exact LexicalWitness.run_sound env expr result lex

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
      | .letE (.lit v) body => infer (LiteralLet.extend env v) body
      | _ => .error e
  termination_by sizeOf expr
  decreasing_by all_goals simp_wf <;> omega

  def inferFields (env : Env) : List (Nat × Expr) → Except InferError Records.Packet
    | [] => .ok Records.empty
    | (label, expr) :: tail => addField label (infer env expr) (inferFields env tail)
  termination_by fields => sizeOf fields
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
  | .record _ | .field _ _ | .app _ _ | .letE (.lit _) _ => true
  | _ => false

theorem outsideExtension_eq (env : Env) (e : Expr) (ordinary : extensionBoundary e = false) :
    infer env e = inferBase env e := by
  rw [infer.eq_1]
  cases found : inferBase env e with
  | ok result => rfl
  | error why =>
    cases e with
    | letE rhs body => cases rhs <;> simp_all [extensionBoundary]
    | _ => simp_all [extensionBoundary]

theorem infer_literal_let (env : Env) (value : Literal) (body : Expr) :
    infer env (.letE (.lit value) body) = infer (LiteralLet.extend env value) body := by
  rw [infer.eq_1, show inferBase env (.letE (.lit value) body) = .error .untypable from rfl]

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
    (motive_3 := fun _ => True)
    (motive_4 := fun pair => ∀ env, GoodResult env pair.2)
    (motive_5 := fun _ => True)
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
    intro rhs body _ ih env
    cases rhs with
    | lit value =>
      intro out hit
      rw [infer_literal_let] at hit
      have good := ih (LiteralLet.extend env value) out hit
      exact ⟨good.1,fun t inst => LiteralLet.letBackward (good.2 t inst)⟩
    | _ => exact ordinarySound env _ rfl
  case ctor => intro f t env; exact ordinarySound env (.ctor f t) rfl
  case caseE => intro value arms _ _ env; exact ordinarySound env (.caseE value arms) rfl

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
