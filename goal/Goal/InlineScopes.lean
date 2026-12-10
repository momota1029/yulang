import Goal.InlineGuard
import Goal.ScopeEquiv
import Goal.ExprEquality
import Goal.FieldDemand
set_option autoImplicit false
set_option warningAsError true

namespace Yulang.Goal.LiteralProjection

open CastExtension

def firstField (key : Nat) : List (Nat × Expr) → Option Expr
  | [] => none
  | (l,e)::xs => if l=key then some e else firstField key xs

def Fits (u : MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | .producer,t => Subtype u t
  | .demand,t => Accepts CastTable.empty u t

private def RecordLayer (enums : List EnumDecl) (ctx : List Binding) (src : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match src with
  | .record fs => ∃ shape, FieldsTyping enums ctx fs shape ∧ Fits (.record shape) t
  | _ => True

theorem recordLayer {enums : List EnumDecl} {ctx : List Binding} {src : Expr}
    {p : Polarity} {t : Ty Empty p} (derivation : LocalTyping enums ctx src t) :
    RecordLayer enums ctx src t := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} ty _ => RecordLayer enums scope e ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := derivation)
  all_goals try (intros; exact True.intro)
  case record =>
    intro scope fields ty h _
    exact ⟨ty,h,Order.subtype_refl _⟩
  case subsume =>
    intro scope e u v _ low ih
    cases e <;> try exact True.intro
    obtain ⟨row,declared,accept⟩ := ih
    exact ⟨row,declared,Order.subtype_trans accept low⟩
  case check =>
    intro scope e u d _ fit ih
    cases e <;> try exact True.intro
    obtain ⟨row,declared,accept⟩ := ih
    exact ⟨row,declared,accept CastTable.empty d fit⟩

private def ProjectionLayer (enums : List EnumDecl) (ctx : List Binding) (e : Expr)
    {p : Polarity} (ty : Ty Empty p) : Prop :=
  match p,e with
  | .producer,.field src l =>
    ∃ u : MonoTy, LocalTyping enums ctx src (.record (.cons l u .nil)) ∧ Subtype u ty
  | _,_ => True

theorem projectionLayer {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {ty : Ty Empty p} (derivation : LocalTyping enums ctx e ty) :
    ProjectionLayer enums ctx e ty := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} t _ => ProjectionLayer enums scope e t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := derivation)
  all_goals try (intros; exact True.intro)
  case field =>
    intro p scope src l t actual _
    cases p
    · exact ⟨t,actual,Order.subtype_refl _⟩
    · exact True.intro
  case subsume =>
    intro ctx e u v _ below ih
    cases e <;> try exact True.intro
    obtain ⟨base,source,low⟩ := ih
    exact ⟨base,source,Order.subtype_trans low below⟩
  case var => intro p; cases p <;> intros <;> trivial
  case letValue => intro p; cases p <;> intros <;> trivial
  case letMono => intro p; cases p <;> intros <;> trivial

theorem read_first {enums : List EnumDecl} {ctx : List Binding}
    {fs : List (Nat × Expr)} {row : RecordTy Empty .producer}
    (typed : FieldsTyping enums ctx fs row) (key : Nat) {chosen : Expr}
    (visible : firstField key fs = some chosen) :
    ∃ u : MonoTy, fieldAt row key = some u ∧ LocalTyping enums ctx chosen u := by
  induction fs generalizing row with
  | nil => simp [firstField] at visible
  | cons hd rest ih =>
    rcases hd with ⟨label,expr⟩
    cases typed with
    | cons headTyped tailTyped =>
      by_cases h : label=key
      · simp [firstField,h] at visible
        subst chosen
        exact ⟨_,by simp [fieldAt,h],headTyped⟩
      · obtain ⟨u,take,usingType⟩ := ih tailTyped (by simpa [firstField,h] using visible)
        exact ⟨u,by simp [fieldAt,h,take],usingType⟩

theorem assign_first {enums : List EnumDecl} {ctx : List Binding}
    {fs : List (Nat × Expr)} {row : RecordTy Empty .producer}
    (typed : FieldsTyping enums ctx fs row) (key : Nat) {chosen : Expr}
    (visible : firstField key fs = some chosen) (u : MonoTy)
    (newType : LocalTyping enums ctx chosen u) :
    ∃ revised, FieldsTyping enums ctx fs revised ∧ fieldAt revised key = some u := by
  induction fs generalizing row with
  | nil => simp [firstField] at visible
  | cons hd rest ih =>
    rcases hd with ⟨label,expr⟩
    cases typed with
    | cons headTyped tailTyped =>
      by_cases h : label=key
      · simp [firstField,h] at visible
        subst chosen
        exact ⟨_,.cons newType tailTyped,by simp [fieldAt,h]⟩
      · obtain ⟨r,checked,read⟩ := ih tailTyped (by simpa [firstField,h] using visible)
        exact ⟨_,.cons headTyped checked,by simp [fieldAt,h,read]⟩

/-- A projected written record checks all fields, including nonvisible
duplicates. Its *result* depends only on the first visible field and its
own type in the same capture context. A demanded result still needs a
real producer witness of the selected value. -/
theorem literal_projection_exact (enums : List EnumDecl) (ctx : List Binding)
    (fs : List (Nat × Expr)) (key : Nat) (chosen : Expr)
    (visible : firstField key fs = some chosen) {p : Polarity} (claim : Ty Empty p) :
    LocalTyping enums ctx (.field (.record fs) key) claim ↔
      (∃ row, FieldsTyping enums ctx fs row) ∧
      (∃ u : MonoTy, LocalTyping enums ctx chosen u ∧ Fits u claim) := by
  constructor
  · intro typed
    cases p with
    | producer =>
      obtain ⟨initial,source,low⟩ := projectionLayer typed
      obtain ⟨row,hasAll,sub⟩ := recordLayer source
      obtain ⟨u,select,output⟩ := read_first hasAll key visible
      exact ⟨⟨row,hasAll⟩,⟨u,output,Order.subtype_trans (Records.subtype_of_field select sub) low⟩⟩
    | demand =>
      have source := (FieldDemand.field_demand_iff enums ctx (.record fs) key claim).mp typed
      obtain ⟨row,hasAll,sub⟩ := recordLayer source
      obtain ⟨u,select,output⟩ := read_first hasAll key visible
      obtain ⟨w,find,fit⟩ := (RecordOrder.record_acceptance _ _ _).mp sub key claim (by simp [fieldAt])
      have eq : u=w := Option.some.inj (select.symm.trans find)
      subst w
      exact ⟨⟨row,hasAll⟩,⟨u,output,fit⟩⟩
  · rintro ⟨⟨row,hasAll⟩,⟨u,own,ready⟩⟩
    obtain ⟨revised,all,selected⟩ := assign_first hasAll key visible u own
    have returned : LocalTyping enums ctx (.field (.record fs) key) u :=
      LocalTyping.field (LocalTyping.subsume (LocalTyping.record all)
        (RecordOrder.singletonProjection revised key u selected))
    cases p with
    | producer => exact LocalTyping.subsume returned ready
    | demand => exact LocalTyping.check returned ready
private theorem live_fields {enums : List EnumDecl} {ctx : List Binding}
    (rows : List (Nat × Expr)) : (∃ shape, FieldsTyping enums ctx rows shape) ↔
      ∀ p ∈ rows, ∃ t : MonoTy, LocalTyping enums ctx p.2 t := by
  induction rows with
  | nil => simp; exact ⟨_,FieldsTyping.nil⟩
  | cons hd rows ih =>
    rcases hd with ⟨k,body⟩
    constructor
    · rintro ⟨shape,wt⟩ p mem
      cases wt with
      | cons typed rest =>
        rcases List.mem_cons.mp mem with first | later
        · subst p
          exact ⟨_,typed⟩
        · exact ih.mp ⟨_,rest⟩ p later
    · intro every
      obtain ⟨t,w⟩ := every (k,body) List.mem_cons_self
      obtain ⟨fields,checked⟩ := ih.mpr (fun p mem => every p (List.mem_cons_of_mem _ mem))
      exact ⟨_,FieldsTyping.cons w checked⟩

/-- A selected value keeps its projection wrapper. Occurrences of exactly
that same source term are redundant liveness obligations in the current
lexical context, irrespective of their field label. All other RHSs remain. -/
def keepRows (selected : Expr) (key : Nat) (rows : List (Nat × Expr)) :
    List (Nat × Expr) :=
  (key,selected) :: rows.filter (fun row => !(ExprEquality.same selected row.2))

def compactProjection (rows : List (Nat × Expr)) (key : Nat) : Expr :=
  match firstField key rows with
  | none => .field (.record rows) key
  | some selected => .field (.record (keepRows selected key rows)) key

/-- Moving the first visible selected RHS to the leading position leaves
this projected expression unchanged at either polarity. In particular we
do not replace the projection with the raw selected expression, which can
have additional demand typing when it directly reads a parameter. -/
theorem compactProjection_exact (enums : List EnumDecl) (ctx : List Binding)
    (rows : List (Nat × Expr)) (key : Nat)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.field (.record rows) key) t ↔
      LocalTyping enums ctx (compactProjection rows key) t := by
  cases first : firstField key rows with
  | none => simp [compactProjection,first]
  | some selected =>
    have new : firstField key (keepRows selected key rows) = some selected := by
      simp [keepRows,firstField]
    rw [compactProjection,first,literal_projection_exact enums ctx rows key selected first,
      literal_projection_exact enums ctx _ key selected new]
    constructor
    · rintro ⟨old,own⟩
      refine ⟨(live_fields _).mpr ?_,own⟩
      intro row present
      rcases List.mem_cons.mp present with seen | rest
      · subst row
        obtain ⟨u,checked,_⟩ := own
        exact ⟨u,checked⟩
      · exact (live_fields _).mp old _ (List.mem_filter.mp rest).1
    · rintro ⟨new,own⟩
      refine ⟨(live_fields _).mpr ?_,own⟩
      intro row present
      cases identical : ExprEquality.same selected row.2 with
      | false =>
        have kept : row ∈ keepRows selected key rows :=
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨present,by simp [identical]⟩)
        exact (live_fields _).mp new row kept
      | true =>
        obtain ⟨u,checked,_⟩ := own
        rw [← (ExprEquality.exact _ _).mp identical]
        exact ⟨u,checked⟩

/-- No change to syntactic value restriction; this isn't a new inferred
typing branch, just an exactly equivalent projection recipe. -/
theorem compactProjection_isNonvalue (rows : List (Nat × Expr)) (key : Nat) :
    (compactProjection rows key).isValue = false := by
  unfold compactProjection
  split <;> rfl


def hasRepeatedSelected (rows : List (Nat × Expr)) (key : Nat) : Bool :=
  match firstField key rows with
  | none => false
  | some chosen => 1 < (rows.filter fun item => ExprEquality.same chosen item.2).length

def compactField : Expr → Nat → Expr
  | .record rows, key =>
    if hasRepeatedSelected rows key then compactProjection rows key else .field (.record rows) key
  | other, key => .field other key

mutual
  def sourceOpportunity : Expr → Bool
    | .lam e => sourceOpportunity e
    | .app f a => sourceOpportunity f || sourceOpportunity a
    | .letE f a =>
      (f.isValue && InlineGuard.usesSlot 0 a) || sourceOpportunity f || sourceOpportunity a
    | .field recv key =>
      (match recv with | .record rows => hasRepeatedSelected rows key | _ => false) ||
        sourceOpportunity recv
    | .record rows => sourceOpportunityRows rows
    | .caseE s arms => sourceOpportunity s || sourceOpportunityArms arms
    | _ => false
  termination_by structural e => e
  def sourceOpportunityRows : List (Nat × Expr) → Bool
    | [] => false
    | (_,term)::rows => sourceOpportunity term || sourceOpportunityRows rows
  termination_by structural rs => rs
  def sourceOpportunityArms : List (Pattern × Expr) → Bool
    | [] => false
    | (_,term)::arms => sourceOpportunity term || sourceOpportunityArms arms
  termination_by structural as => as
end

theorem compactField_exact (enums : List EnumDecl) (ctx : List Binding) (recv : Expr) (key : Nat)
    (p : Polarity) (t : Ty Empty p) :
    LocalTyping enums ctx (.field recv key) t ↔ LocalTyping enums ctx (compactField recv key) t := by
  cases recv with
  | record rows =>
    by_cases h : hasRepeatedSelected rows key = true
    · simpa only [compactField,h,ite_true] using compactProjection_exact enums ctx rows key t
    · simp [compactField,h]
  | _ => exact Iff.rfl

end Yulang.Goal.LiteralProjection

namespace Yulang.Goal.InlineGuard

open AliasVariables TypingLayer AliasScope

def prepareWith (lower : Nat → Expr → Expr → Expr) (arity : Nat) (before after body : Expr) : Expr :=
  if before.isValue = after.isValue then lower arity after body else lower arity before body

abbrev prepare := prepareWith atRoot

mutual
  def underWith (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (arity : Nat) : Expr → Expr
    | .lam body => .lam (underWith lower project (arity+1) body)
    | .letE rhs body => prepareWith lower arity rhs (underWith lower project arity rhs) (underWith lower project (arity+1) body)
    | .app fn arg => .app (underWith lower project arity fn) (underWith lower project arity arg)
    | .record fields => .record (underFieldsWith lower project arity fields)
    | .field source label => project (underWith lower project arity source) label
    | .caseE src arms => .caseE (underWith lower project arity src) (underArmsWith lower project arity arms)
    | rest => rest
  termination_by structural term => term

  def underFieldsWith (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (arity : Nat) : List (Nat × Expr) → List (Nat × Expr)
    | [] => []
    | (label,term)::rest => (label,underWith lower project arity term)::underFieldsWith lower project arity rest
  termination_by structural fields => fields
  def underArmsWith (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (arity : Nat) : List (Pattern × Expr) → List (Pattern × Expr)
    | [] => []
    | (pat,body)::rest =>
      (pat,underWith lower project (arity+binderCount pat) body)::underArmsWith lower project arity rest
  termination_by structural arms => arms

end

private def InScope (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ {p : Polarity} (type : Ty Empty p),
      LocalTyping enums ctx source type ↔ LocalTyping enums ctx (underWith lower project ctx.length source) type

private def InRows (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (fields : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ (type : RecordTy Empty .producer),
      FieldsTyping enums ctx fields type ↔ FieldsTyping enums ctx (underFieldsWith lower project ctx.length fields) type

private def InArms (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (arms : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
    ∀ (input output : MonoTy),
      ArmsTyping enums ctx input arms output ↔ ArmsTyping enums ctx input (underArmsWith lower project ctx.length arms) output

theorem underWith_patterns (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr) (arity : Nat) (arms : List (Pattern × Expr)) :
    (underArmsWith lower project arity arms).map Prod.fst = arms.map Prod.fst := by
  induction arms with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨pat,body⟩
    simp [underArmsWith,ih]

/-- Compare every producer and demand judgment at the original source,
including when only a deeply nested subexpression uses a copied value. -/
theorem underWith_iff (lower : Nat → Expr → Expr → Expr) (project : Expr → Nat → Expr)
    (equiv : ∀ (enums : List EnumDecl) (ctx : List Binding) (recv : Expr) (key : Nat)
      (p : Polarity) (t : Ty Empty p),
      LocalTyping enums ctx (.field recv key) t ↔ LocalTyping enums ctx (project recv key) t)
    (lets : ∀ (enums : List EnumDecl) (ctx : List Binding), AllLive enums ctx →
      ∀ (rhs body : Expr) {p : Polarity} (t : Ty Empty p),
        LocalTyping enums ctx (.letE rhs body) t ↔ LocalTyping enums ctx (lower ctx.length rhs body) t)
    (source : Expr) : InScope lower project source := by
  apply Expr.rec (motive_1 := (InScope lower project)) (motive_2 := (InRows lower project))
    (motive_3 := (InArms lower project)) (motive_4 := fun p => (InScope lower project) p.2)
    (motive_5 := fun p => (InScope lower project) p.2) (t := source)
  all_goals try (intros; exact True.intro)
  case var => intro _ _ _ _ _ _; exact Iff.rfl
  case lit => intro _ _ _ _ _ _; exact Iff.rfl
  case lam =>
    intro body ih enums ctx live p type
    have forward : LocalTyping enums ctx (.lam body) type →
        LocalTyping enums ctx (.lam (underWith lower project (ctx.length+1) body)) type := by
      intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | lambda old =>
        apply LocalTyping.lam
        exact (ih enums (.parameter _::ctx) (liveCons live (parameterLives enums _)) _).mp old
      | other impossible _ => exact False.elim impossible
    have backwards : LocalTyping enums ctx (.lam (underWith lower project (ctx.length+1) body)) type →
        LocalTyping enums ctx (.lam body) type := by
      intro normalized
      apply TypingLayer.map normalized ctx _
      intro q t raw
      cases raw with
      | lambda old =>
        apply LocalTyping.lam
        exact (ih enums (.parameter _::ctx) (liveCons live (parameterLives enums _)) _).mpr old
      | other impossible _ => exact False.elim impossible
    exact ⟨forward,backwards⟩
  case letE =>
    intro rhs body ihR ihB enums ctx live p type
    let changed := underWith lower project ctx.length rhs
    let normalized := if rhs.isValue = changed.isValue then changed else rhs
    have sameVal : rhs.isValue = normalized.isValue := by
      by_cases h : rhs.isValue = changed.isValue <;> simp [normalized,h]
    have sameRhs (q : Polarity) (u : Ty Empty q) :
        LocalTyping enums ctx rhs u ↔ LocalTyping enums ctx normalized u := by
      by_cases h : rhs.isValue = changed.isValue
      · simpa [normalized,h,changed] using ihR enums ctx live u
      · simp [normalized,h]
    have shape : underWith lower project ctx.length (.letE rhs body) =
        lower ctx.length normalized (underWith lower project (ctx.length+1) body) := by
      by_cases h : rhs.isValue = changed.isValue <;> simp [underWith,prepareWith,normalized,← show changed = underWith lower project ctx.length rhs from rfl,h]
    rw [shape]
    refine Iff.trans ?_ (lets enums ctx live _ _ type)
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        have ready := (sameRhs _ _).mp r
        have adjusted := (ScopeEquiv.retarget_poly sameRhs _).mp old
        exact LocalTyping.letValue (sameVal.symm.trans v) ready
          ((ihB enums (.poly normalized ctx::ctx) (liveCons live ⟨_,BindingTyping.poly ready⟩) _).mp adjusted)
      | monoLet r old =>
        exact LocalTyping.letMono ((sameRhs _ _).mp r)
          ((ihB enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mp old)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | valueLet v r old =>
        have ready := (sameRhs _ _).mpr r
        have adjusted := (ihB enums (.poly normalized ctx::ctx)
          (liveCons live ⟨_,BindingTyping.poly r⟩) _).mpr old
        exact LocalTyping.letValue (sameVal.trans v) ready ((ScopeEquiv.retarget_poly sameRhs _).mpr adjusted)
      | monoLet r old =>
        exact LocalTyping.letMono ((sameRhs _ _).mpr r)
          ((ihB enums (.mono _::ctx) (liveCons live ⟨_,BindingTyping.mono⟩) _).mpr old)
      | other impossible _ => exact False.elim impossible
  case app =>
    intro fn arg fIH aIH enums ctx live p type
    change LocalTyping enums ctx (.app fn arg) type ↔
      LocalTyping enums ctx (.app (underWith lower project ctx.length fn) (underWith lower project ctx.length arg)) type
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | applyE callable checked =>
        exact LocalTyping.app ((fIH enums ctx live _).mp callable) ((aIH enums ctx live _).mp checked)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | applyE callable checked =>
        exact LocalTyping.app ((fIH enums ctx live _).mpr callable) ((aIH enums ctx live _).mpr checked)
      | other impossible _ => exact False.elim impossible
  case field =>
    intro source label ih enums ctx live p type
    have descend : LocalTyping enums ctx (.field source label) type ↔
        LocalTyping enums ctx (.field (underWith lower project ctx.length source) label) type := by
      constructor
      · intro original
        apply TypingLayer.map original ctx _
        intro q t raw
        cases raw with
        | fieldE r => exact LocalTyping.field ((ih enums ctx live _).mp r)
        | other impossible _ => exact False.elim impossible
      · intro transformed
        apply TypingLayer.map transformed ctx _
        intro q t raw
        cases raw with
        | fieldE r => exact LocalTyping.field ((ih enums ctx live _).mpr r)
        | other impossible _ => exact False.elim impossible
    exact descend.trans (equiv enums ctx _ label p type)
  case record =>
    intro fields ih enums ctx live p type
    constructor
    · intro original
      apply TypingLayer.map original ctx _
      intro q t raw
      cases raw with
      | recordE rows => exact LocalTyping.record ((ih enums ctx live _).mp rows)
      | other impossible _ => exact False.elim impossible
    · intro transformed
      change LocalTyping enums ctx (.record (underFieldsWith lower project ctx.length fields)) type at transformed
      apply TypingLayer.map transformed ctx _
      intro q t raw
      cases raw with
      | recordE rows => exact LocalTyping.record ((ih enums ctx live _).mpr rows)
      | other impossible _ => exact False.elim impossible
  case ctor => intro _ _ _ _ _ _ _; exact Iff.rfl
  case caseE =>
    intro src arms sIH aIH enums ctx live p ty
    change LocalTyping enums ctx (.caseE src arms) ty ↔
      LocalTyping enums ctx (.caseE (underWith lower project ctx.length src) (underArmsWith lower project ctx.length arms)) ty
    have patterns := underWith_patterns lower project ctx.length arms
    constructor <;> intro typed
    · apply TypingLayer.map typed ctx _
      intro q u raw
      cases raw with
      | caseDirect before inhabited cover all =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ ctx _ _ _ _
          (same_patterns_nonempty patterns inhabited) (ClosedCase.covered_relabel_bodies patterns cover)
          ((sIH enums ctx live _).mp before) ((aIH enums ctx live _ _).mp all)
      | other impossible _ => exact False.elim impossible
    · apply TypingLayer.map typed ctx _
      intro q u raw
      cases raw with
      | caseDirect before inhabited cover all =>
        exact ClosedCase.localTypingWithCover ⟨[],enums⟩ ctx _ _ _ _
          (same_patterns_nonempty patterns.symm inhabited) (ClosedCase.covered_relabel_bodies patterns.symm cover)
          ((sIH enums ctx live _).mpr before) ((aIH enums ctx live _ _).mpr all)
      | other impossible _ => exact False.elim impossible
  case nil => intro _ _ _ _; exact Iff.rfl
  case cons =>
    intro head tail ihHead ihTail enums ctx live row
    rcases head with ⟨label,term⟩
    constructor
    · intro typed
      cases typed with
      | cons first rest =>
        exact FieldsTyping.cons ((ihHead enums ctx live _).mp first)
          ((ihTail enums ctx live _).mp rest)
    · intro typed
      change FieldsTyping enums ctx ((label,underWith lower project ctx.length term)::underFieldsWith lower project ctx.length tail) row at typed
      cases typed with
      | cons first rest =>
        exact FieldsTyping.cons ((ihHead enums ctx live _).mpr first)
          ((ihTail enums ctx live _).mpr rest)
  case nil => intro enums ctx live i t; exact Iff.rfl
  case cons =>
    intro head rest hIH tIH enums ctx live input out
    rcases head with ⟨pat,body⟩
    constructor <;> intro typed
    · cases typed with
      | cons bound first tail =>
        rename_i vals
        have len := matches_length bound
        have result := (hIH enums (vals.map Binding.mono++ctx) (prefixLive enums ctx vals live) _).mp first
        exact ArmsTyping.cons bound (by simpa [List.length_append,len,Nat.add_comm] using result)
          ((tIH enums ctx live _ _).mp tail)
    · change ArmsTyping enums ctx input
        ((pat,underWith lower project (ctx.length+binderCount pat) body)::underArmsWith lower project ctx.length rest) out at typed
      cases typed with
      | cons bound first tail =>
        rename_i vals
        have len := matches_length bound
        apply ArmsTyping.cons bound _ ((tIH enums ctx live _ _).mpr tail)
        apply (hIH enums (vals.map Binding.mono++ctx) (prefixLive enums ctx vals live) _).mpr
        simpa [List.length_append,len,Nat.add_comm] using first
  case mk => intro _ _ ih; exact ih
  case mk => intro _ _ ih; exact ih


abbrev under := underWith atRoot Expr.field
abbrev underFields := underFieldsWith atRoot Expr.field
abbrev underArms := underArmsWith atRoot Expr.field

theorem under_patterns (arity : Nat) (arms : List (Pattern × Expr)) :
    (underArms arity arms).map Prod.fst = arms.map Prod.fst :=
  underWith_patterns atRoot Expr.field arity arms

theorem under_iff (source : Expr) : InScope atRoot Expr.field source :=
  underWith_iff atRoot Expr.field (fun _ _ _ _ _ _ => Iff.rfl) atRoot_iff source

abbrev underCompact := underWith atRootUsed LiteralProjection.compactField

theorem underCompact_iff (source : Expr) : InScope atRootUsed LiteralProjection.compactField source :=
  underWith_iff atRootUsed LiteralProjection.compactField LiteralProjection.compactField_exact atRootUsed_iff source

end Yulang.Goal.InlineGuard

