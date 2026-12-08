import Goal.LiteralLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasVariables

private def Target (enums : List EnumDecl) (src : List Binding) (term : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match term with
  | .var i => ∀ (dst : List Binding) (j : Nat),
      (∀ b (mode : Polarity) (u : Ty Empty mode), src[i]? = some b →
        BindingTyping enums b u → LocalTyping enums dst (.var j) u) →
      LocalTyping enums dst (.var j) t
  | _ => True

/-- Every variable judgment is a binding read, optionally followed by
subsumption or a check. Transporting that read preserves both polarities. -/
theorem transport {enums : List EnumDecl} {src : List Binding} {term : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums src term t) : Target enums src term t := by
  apply LocalTyping.rec
    (motive_1 := fun ctx e {_} u _ => Target enums ctx e u)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro p ctx i b t found h _ dest j replace
    exact replace b p t found h
  case subsume =>
    intro ctx e t u _ below ih
    cases e <;> try exact True.intro
    intro dst j replacement
    exact LocalTyping.subsume (ih dst j replacement) below
  case check =>
    intro ctx e t u _ fits ih
    cases e <;> try exact True.intro
    intro dst j replacement
    exact LocalTyping.check (ih dst j replacement) fits

theorem relocate {enums : List EnumDecl} {src dst : List Binding} {i j : Nat}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums src (.var i) t)
    (look : src[i]? = dst[j]?) : LocalTyping enums dst (.var j) t :=
  transport typed dst j (fun _ _ _ seen h => LocalTyping.var (look.symm.trans seen) h)

theorem monoHead {enums : List EnumDecl} {src dst : List Binding} {j : Nat}
    {u : MonoTy} {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums (.mono u :: src) (.var 0) t)
    (plain : LocalTyping enums dst (.var j) u) : LocalTyping enums dst (.var j) t := by
  apply transport typed dst j
  intro b mode ty found h
  simp at found
  subst b
  cases h
  exact plain

theorem polyAliasHead {enums : List EnumDecl} {src : List Binding} {i : Nat}
    {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums (.poly (.var i) src :: src) (.var 0) t) :
    LocalTyping enums src (.var i) t := by
  apply transport typed src i
  intro b mode ty found h
  simp at found
  subst b
  cases h with
  | poly original => exact original

theorem introduceAlias {enums : List EnumDecl} {src : List Binding} {i : Nat}
    {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums src (.var i) t) :
    LocalTyping enums (.poly (.var i) src :: src) (.var 0) t :=
  LocalTyping.var rfl (BindingTyping.poly typed)

def AllLive (enums : List EnumDecl) (ctx : List Binding) : Prop :=
  ∀ i, i < ctx.length → ∃ t : MonoTy, LocalTyping enums ctx (.var i) t

theorem liveCons {enums : List EnumDecl} {ctx : List Binding} {b : Binding}
    (well : AllLive enums ctx) (lives : ∃ t : MonoTy, BindingTyping enums b t) :
    AllLive enums (b::ctx) := by
  intro i valid
  cases i with
  | zero =>
    obtain ⟨t,p⟩ := lives
    exact ⟨t, LocalTyping.var rfl p⟩
  | succ i =>
    obtain ⟨t,p⟩ := well i (by simpa using valid)
    exact ⟨t,relocate p rfl⟩

theorem parameterLives (enums : List EnumDecl) (d : Demand) :
    ∃ t : MonoTy, BindingTyping enums (.parameter d) t := by
  refine ⟨.any,BindingTyping.parameter ?_⟩
  intro casts k q seen
  cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  all_goals exact CastExtension.triv _ _ _

theorem signatureLives (enums : List EnumDecl) (s : Signature) :
    ∃ t : MonoTy, BindingTyping enums (.signature s) t := by
  let a : (p : Polarity) → Fin s.parameters → Ty Empty p := fun _ _ => .any
  refine ⟨(s.body.toTy .producer).subst a,BindingTyping.signature ⟨a,Intro.anyCompatible,?_,rfl⟩⟩
  simp

theorem signaturesLive (enums : List EnumDecl) (ss : List Signature) :
    AllLive enums (ss.map Binding.signature) := by
  induction ss with
  | nil => intro _ h; simp at h
  | cons s ss ih => exact liveCons ih (signatureLives enums s)

end Yulang.Goal.AliasVariables
