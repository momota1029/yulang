import Goal.LiteralLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.BoundlessLet

mutual
  def read {α : Type} {p : Polarity} : Ty α p → Option (AnnotationTy α)
    | .param i => some (.param i)
    | .int => some .int
    | .bool => some .bool
    | .unit => some .unit
    | .never => some .never
    | .any => some .any
    | .nominal i => some (.nominal i)
    | .union _ _ | .inter _ _ => none
    | .arrow d o => (read d).bind (fun d' => (read o).map (AnnotationTy.arrow d'))
    | .record r => (readRow r).map AnnotationTy.record

  def readRow {α : Type} {p : Polarity} : RecordTy α p → Option (List (Nat × AnnotationTy α))
    | .nil => some []
    | .cons l t tail => (read t).bind (fun t' => (readRow tail).map (fun r => (l,t')::r))
end

private def rowPart {α : Type} {p : Polarity} : Ty α p → RecordTy α p
  | .record r => r
  | _ => .nil

mutual
  theorem reads_exact {α : Type} {p : Polarity} (ty : Ty α p) (ann : AnnotationTy α)
      (readback : read ty = some ann) : ann.toTy p = ty := by
    cases ty with
    | arrow d r =>
      cases hd : read d with
      | none => simp [read,hd] at readback
      | some da =>
        cases hr : read r with
        | none => simp [read,hd,hr] at readback
        | some ra =>
          simp [read,hd,hr] at readback
          subst ann
          change Ty.arrow (da.toTy p.flip) (ra.toTy p) = .arrow d r
          rw [reads_exact d da hd,reads_exact r ra hr]
    | record fields =>
      cases hr : readRow fields with
      | none => simp [read,hr] at readback
      | some row =>
        simp [read,hr] at readback
        subst ann
        exact reads_row_exact fields row hr
    | _ => simp [read] at readback <;> (subst ann; rfl)
  theorem reads_row_exact {α : Type} {p : Polarity} (row : RecordTy α p)
      (ann : List (Nat × AnnotationTy α)) (readback : readRow row = some ann) :
      (AnnotationTy.record ann).toTy p = .record row := by
    cases row with
    | nil => simp [readRow] at readback; subst ann; rfl
    | cons label head tail =>
      cases hd : read head with
      | none => simp [readRow,hd] at readback
      | some x =>
        cases hr : readRow tail with
        | none => simp [readRow,hd,hr] at readback
        | some xs =>
          simp [readRow,hd,hr] at readback
          subst ann
          have ht := reads_exact head x hd
          have hh : rowPart ((AnnotationTy.record xs).toTy p) = tail :=
            congrArg rowPart (reads_row_exact tail xs hr)
          change Ty.record (.cons label (x.toTy p) (rowPart ((AnnotationTy.record xs).toTy p))) =
            Ty.record (.cons label head tail)
          rw [ht,hh]
end

/-- Re-open a value with the same model set at each occurrence. Nonempty
bindings are never discarded to fit the signature type. -/
def fromScheme (scheme : Scheme) : Option Signature :=
  if scheme.bounds.isEmpty then (read scheme.body).map (fun t => ⟨scheme.parameters,t⟩)
  else none

theorem same_instances (scheme : Scheme) (sig : Signature) (found : fromScheme scheme = some sig)
    (ty : MonoTy) : sig.Instance ty ↔ scheme.Instance ty := by
  rcases scheme with ⟨n,bs,body⟩
  cases bs with
  | cons b rest => simp [fromScheme] at found
  | nil =>
    cases computed : read body with
    | none => simp [fromScheme,computed] at found
    | some candidate =>
      simp [fromScheme,computed] at found
      subst sig
      change Scheme.Instance ⟨n,[],candidate.toTy .producer⟩ ty ↔
        Scheme.Instance ⟨n,[],body⟩ ty
      rw [reads_exact body candidate computed]

def extend (env : Env) (sig : Signature) : Env := ⟨sig::env.locals,env.enums⟩

private def Readback (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | _, out =>
  match e with
  | .letE rhs body =>
    (∃ t : MonoTy, LocalTyping enums ctx rhs t ∧ LocalTyping enums (.mono t::ctx) body out) ∨
      LocalTyping enums (.poly rhs ctx::ctx) body out
  | _ => True

private theorem expose {enums : List EnumDecl} {ctx : List Binding} {e : Expr} {p : Polarity}
    {type : Ty Empty p} (typed : LocalTyping enums ctx e type) : Readback enums ctx e type := by
  apply LocalTyping.rec (motive_1 := fun scope term {_} typ _ => Readback enums scope term typ)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro _ _ _ _ _ _ _ _ body _ _
    exact Or.inr body
  case letMono =>
    intro _ _ _ t _ _ rhs body _ _
    exact Or.inl ⟨t,rhs,body⟩
  case subsume =>
    intro c term src dst _ low ih
    cases term with
    | letE rhs body =>
      rcases ih with ⟨ty,r,b⟩ | b
      · exact Or.inl ⟨ty,r,LocalTyping.subsume b low⟩
      · exact Or.inr (LocalTyping.subsume b low)
    | _ => exact True.intro
  case check =>
    intro c term src dst _ fits ih
    cases term with
    | letE rhs body =>
      rcases ih with ⟨ty,r,b⟩ | b
      · exact Or.inl ⟨ty,r,LocalTyping.check b fits⟩
      · exact Or.inr (LocalTyping.check b fits)
    | _ => exact True.intro

private def RhsInScope (enums : List EnumDecl) (ctx : List Binding) (term : Expr) : Prop :=
  match term with
  | .letE rhs _ => ∃ t : MonoTy, LocalTyping enums ctx rhs t
  | _ => True

private theorem rhs_in_scope {enums : List EnumDecl} {ctx : List Binding} {term : Expr} {p : Polarity}
    {t : Ty Empty p} (typed : LocalTyping enums ctx term t) : RhsInScope enums ctx term := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} _ _ => RhsInScope enums scope e)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro _ _ _ _ _ _ _ rhs _ _ _
    exact ⟨_,rhs⟩
  case letMono =>
    intro _ _ _ _ _ _ rhs _ _ _
    exact ⟨_,rhs⟩
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih

theorem rhs_typable (env : Env) (source body : Expr) (t : MonoTy)
    (typed : Typing env (.letE source body) t) : ∃ r, Typing env source r :=
  rhs_in_scope typed

theorem rebind_sound (env : Env) (rhs body : Expr) (sig : Signature) (out : MonoTy)
    (value : rhs.isValue = true) (rhsTyped : ∃ t, Typing env rhs t)
    (rhsSound : ∀ t, sig.Instance t → Typing env rhs t)
    (bodyTyped : Typing (extend env sig) body out) : Typing env (.letE rhs body) out := by
  let ctx := env.locals.map Binding.signature
  obtain ⟨original,source⟩ := rhsTyped
  refine LocalTyping.letValue value source (LiteralLet.transport bodyTyped (.cons (.direct ?_)
    (LiteralLet.sameContext _ ctx)))
  intro mode result target i found how
  cases how with
  | signature inst => exact LocalTyping.var found (BindingTyping.poly (rhsSound _ inst))

theorem rebind_covers (env : Env) (rhs body : Expr) (sig : Signature) (out : MonoTy)
    (source : ∀ ty, Typing env rhs ty → ∃ t, sig.Instance t ∧ Subtype t ty)
    (check : ∀ (need : Demand), LocalTyping env.enums (env.locals.map Binding.signature) rhs need →
      ∃ t, Typing env rhs t ∧ Accepts CastTable.empty t need)
    (typed : Typing env (.letE rhs body) out) : Typing (extend env sig) body out := by
  let ctx := env.locals.map Binding.signature
  rcases expose typed with ⟨fixed,proof,inside⟩ | inside
  · obtain ⟨preferred,inst,below⟩ := source fixed proof
    refine LiteralLet.transport inside (.cons (.direct ?_) (LiteralLet.sameContext _ ctx))
    intro mode actual target i found previous
    cases previous
    exact LocalTyping.subsume (LocalTyping.var found (BindingTyping.signature inst)) below
  · refine LiteralLet.transport inside (.cons (.direct ?_) (LiteralLet.sameContext _ ctx))
    intro mode requested target i found previous
    cases previous with
    | poly direct =>
      cases mode with
      | producer =>
        obtain ⟨t,inst,below⟩ := source _ direct
        exact LocalTyping.subsume (LocalTyping.var found (BindingTyping.signature inst)) below
      | demand =>
        obtain ⟨candidate,term,fits⟩ := check _ direct
        obtain ⟨t,inst,below⟩ := source candidate term
        exact LocalTyping.check (LocalTyping.var found (BindingTyping.signature inst))
          (below CastTable.empty _ fits)

/-- A value may be typed via either frozen let rule. The poly scope can
also honor a monomorphic read by reusing the same derivation for that one
type; it makes no assertion that the two scopes are interchangeable for
a nonvalue RHS. -/
theorem body_in_value_scope (env : Env) (rhs body : Expr) (target : MonoTy)
    (typed : Typing env (.letE rhs body) target) :
    LocalTyping env.enums (.poly rhs (env.locals.map Binding.signature)::env.locals.map Binding.signature)
      body target := by
  rcases expose typed with ⟨_,typedRhs,typedBody⟩ | same
  · refine LiteralLet.transport typedBody (.cons (.direct ?_) (LiteralLet.sameContext _ _))
    intro p type ctx i found old
    cases old
    exact LocalTyping.var found (BindingTyping.poly typedRhs)
  · exact same

end Yulang.Goal.BoundlessLet

