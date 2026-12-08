import Goal.LiteralLet
import Goal.Apply

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ComputedLet

/- Read back a single closed annotation only when the scheme's result does
not depend on any solver metavariable. Bounds may still have metavariables.
Intersection and union are deliberately not erased to an annotation. -/
mutual
  def read {α : Type} {p : Polarity} : Ty α p → Option (AnnotationTy (Fin 0))
    | .param _ => none
    | .int => some .int
    | .bool => some .bool
    | .unit => some .unit
    | .never => some .never
    | .any => some .any
    | .nominal i => some (.nominal i)
    | .union _ _ | .inter _ _ => none
    | .arrow d o => (read d).bind (fun d' => (read o).map (AnnotationTy.arrow d'))
    | .record r => (readRow r).map AnnotationTy.record

  def readRow {α : Type} {p : Polarity} : RecordTy α p → Option (List (Nat × AnnotationTy (Fin 0)))
    | .nil => some []
    | .cons l t tail => (read t).bind (fun t' => (readRow tail).map (fun r => (l,t')::r))
end

def closed (a : AnnotationTy (Fin 0)) (p : Polarity) : Ty Empty p :=
  (a.toTy p).subst (fun _ i => i.elim0)

def rowPart {α : Type} {p : Polarity} : Ty α p → RecordTy α p
  | .record r => r
  | _ => .nil

mutual
  theorem read_exact {α : Type} {p : Polarity} (ty : Ty α p)
      (a : (q : Polarity) → α → Ty Empty q) (ann : AnnotationTy (Fin 0))
      (got : read ty = some ann) : ty.subst a = closed ann p := by
    cases ty with
    | arrow d r =>
      cases hd : read d with
      | none => simp [read,hd] at got
      | some da =>
        cases hr : read r with
        | none => simp [read,hd,hr] at got
        | some ra =>
          simp [read,hd,hr] at got
          subst ann
          change Ty.arrow (d.subst a) (r.subst a) =
            Ty.arrow (closed da p.flip) (closed ra p)
          rw [read_exact d a da hd,read_exact r a ra hr]
    | record fields =>
      cases hr : readRow fields with
      | none => simp [read,hr] at got
      | some row =>
        simp [read,hr] at got
        subst ann
        exact readRow_exact fields a row hr
    | _ => simp [read] at got <;> (subst ann; rfl)
  theorem readRow_exact {α : Type} {p : Polarity} (row : RecordTy α p)
      (a : (q : Polarity) → α → Ty Empty q) (ann : List (Nat × AnnotationTy (Fin 0)))
      (got : readRow row = some ann) : (Ty.record row).subst a = closed (.record ann) p := by
    cases row with
    | nil => simp [readRow] at got; subst ann; rfl
    | cons label head tail =>
      cases hd : read head with
      | none => simp [readRow,hd] at got
      | some x =>
        cases hr : readRow tail with
        | none => simp [readRow,hd,hr] at got
        | some xs =>
          simp [readRow,hd,hr] at got
          subst ann
          have low := read_exact head a x hd
          have high := readRow_exact tail a xs hr
          have eq : tail.subst a =
              (rowPart ((AnnotationTy.record xs).toTy p)).subst (fun _ i => i.elim0) := by
            exact congrArg rowPart high
          change Ty.record (.cons label (head.subst a) (tail.subst a)) =
            Ty.record (.cons label (closed x p)
              ((rowPart ((AnnotationTy.record xs).toTy p)).subst (fun _ i => i.elim0)))
          rw [low,eq]
end

def signature (tag : AnnotationTy (Fin 0)) : Signature := ⟨0,tag⟩
def extend (env : Env) (tag : AnnotationTy (Fin 0)) : Env :=
  ⟨signature tag::env.locals,env.enums⟩

theorem scheme_result {s : Scheme} {ann : AnnotationTy (Fin 0)} (found : read s.body = some ann)
    {ty : MonoTy} (inst : s.Instance ty) : ty = closed ann .producer := by
  obtain ⟨a,_,_,rfl⟩ := inst
  exact read_exact s.body a ann found

private theorem signature_instance (a : AnnotationTy (Fin 0)) : (signature a).Instance (closed a .producer) :=
  ⟨fun _ i => i.elim0,fun i => i.elim0,
    (fun b hb => False.elim ((List.not_mem_nil : b ∉ []) hb)),rfl⟩

private theorem signature_only (a : AnnotationTy (Fin 0)) {t : MonoTy} (read : (signature a).Instance t) :
    t = closed a .producer := by
  obtain ⟨v,_,_,rfl⟩ := read
  have empty : v = fun _ i => i.elim0 := by funext p i; exact i.elim0
  rw [empty]
  rfl

theorem closeScope {enums : List EnumDecl} {ctx : List Binding} {body : Expr} {p : Polarity}
    {out : Ty Empty p} {current : MonoTy} {tag : AnnotationTy (Fin 0)}
    (typed : LocalTyping enums (.mono current::ctx) body out)
    (smaller : Subtype (closed tag .producer) current) :
    LocalTyping enums (.signature (signature tag)::ctx) body out := by
  refine LiteralLet.transport typed (.cons (.direct ?_) (LiteralLet.sameContext _ _))
  intro mode requested new i found used
  cases used
  exact LocalTyping.subsume
    (LocalTyping.var found (BindingTyping.signature (signature_instance tag))) smaller

theorem reopenScope {enums : List EnumDecl} {ctx : List Binding} {body : Expr} {p : Polarity}
    {out : Ty Empty p} {tag : AnnotationTy (Fin 0)}
    (typed : LocalTyping enums (.signature (signature tag)::ctx) body out) :
    LocalTyping enums (.mono (closed tag .producer)::ctx) body out := by
  refine LiteralLet.transport typed (.cons (.direct ?_) (LiteralLet.sameContext _ _))
  intro mode requested new i found used
  cases used with
  | signature inst =>
    rw [signature_only tag inst]
    exact LocalTyping.var found BindingTyping.mono

private def Readback (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | _, out =>
  match e with
  | .letE rhs body => rhs.isValue = false →
    ∃ t : MonoTy, LocalTyping enums ctx rhs t ∧ LocalTyping enums (.mono t::ctx) body out
  | _ => True

theorem exposeMono {enums : List EnumDecl} {ctx : List Binding} {e : Expr} {p : Polarity}
    {type : Ty Empty p} (typed : LocalTyping enums ctx e type) : Readback enums ctx e type := by
  apply LocalTyping.rec (motive_1 := fun scope term {_} typ _ => Readback enums scope term typ)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro _ _ rhs _ _ _ val _ _ _ _ no
    rw [val] at no
    contradiction
  case letMono =>
    intro _ _ _ t _ _ rhs body _ _ _
    exact ⟨t,rhs,body⟩
  case subsume =>
    intro c term src dst _ low ih
    cases term with
    | letE rhs body =>
      intro valid
      obtain ⟨ty,r,b⟩ := ih valid
      exact ⟨ty,r,LocalTyping.subsume b low⟩
    | _ => exact True.intro
  case check =>
    intro c term src dst _ fits ih
    cases term with
    | letE rhs body =>
      intro valid
      obtain ⟨ty,r,b⟩ := ih valid
      exact ⟨ty,r,LocalTyping.check b fits⟩
    | _ => exact True.intro

end Yulang.Goal.ComputedLet

