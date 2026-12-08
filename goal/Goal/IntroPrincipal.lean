import Goal.Impl
import Goal.FunctionOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.IntroPrincipal

open Intro

/-- Scope of this proved piece of the source recursion; it is not a condition
on the frozen theorem. In particular it does not include application. -/
def IntroForm : Expr → Prop
  | .lit _ | .var _ => True
  | .lam body => IntroForm body
  | _ => False

private inductive Direct (enums : List EnumDecl) : List Binding → Expr → MonoTy → Prop where
  | var {ctx index binding type} : ctx[index]? = some binding →
      BindingTyping enums binding type → Direct enums ctx (.var index) type
  | lit {ctx v} : Direct enums ctx (.lit v) (literalBody v)
  | lam {ctx d e t} : Direct enums (.parameter d :: ctx) e t →
      Direct enums ctx (.lam e) (.arrow d t)

private def Lower {enums : List EnumDecl}
    (ctx : List Binding) (e : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .demand, _ => True
  | .producer, out => IntroForm e → ∃ t, Direct enums ctx e t ∧ Subtype t out

private theorem normalize {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (h : LocalTyping enums ctx e t) :
    Lower (enums := enums) ctx e t := by
  apply LocalTyping.rec
    (motive_1 := fun scope expr {_} ty _ => Lower (enums := enums) scope expr ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode ctx index binding type find actual _
    cases mode with
    | demand => exact True.intro
    | producer =>
      intro _
      exact ⟨type, Direct.var find actual, Order.subtype_refl _⟩
  case lit =>
    intro ctx v _
    cases v <;> exact ⟨_, Direct.lit, Order.subtype_refl _⟩
  case lam =>
    intro ctx input output body _ ih supports
    obtain ⟨r, direct, lower⟩ := ih supports
    exact ⟨_, Direct.lam direct, FunctionOrder.arrow_result lower input⟩
  case app => intros; exact fun h => False.elim h
  case letValue =>
    intro p ctx rhs type body output _ _ _ _ _
    cases p <;> first | exact True.intro | exact fun h => False.elim h
  case letMono =>
    intro p ctx rhs type body output _ _ _ _
    cases p <;> first | exact True.intro | exact fun h => False.elim h
  case record => intros; exact fun h => False.elim h
  case field =>
    intro p ctx expr label type _ _
    cases p <;> first | exact True.intro | exact fun h => False.elim h
  case ctor => intros; exact fun h => False.elim h
  case caseE => intros; exact fun h => False.elim h
  case subsume =>
    intro ctx expr source target _ sub ih supported
    obtain ⟨r, direct, low⟩ := ih supported
    exact ⟨r,direct,Order.subtype_trans low sub⟩

private abbrev Assign (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

private def Scoped {n : Nat} (ctx : List (Slot n)) (bank next : Nat) : Prop :=
  ∀ slot ∈ ctx, match slot with
    | .bound i => bank ≤ i.val ∧ i.val < next
    | .signature sig => sig.parameters ≤ bank

private theorem coversAny (d : Demand) (casts : CastTable) (depth : Nat) (probe : Probe)
    (h : probe.holdsAt casts depth (.any : MonoTy)) : probe.holdsAt casts depth d := by
  cases depth <;> cases probe <;> simp_all [Probe.holdsAt, Probe.step]

private def putInput {n : Nat} (a : Assign n) (key : Fin n) (input : Demand) :
    Assign n :=
  fun p i => if i = key then
    match p with
    | .producer => .any
    | .demand => input
  else a p i

private theorem putInputGood {n : Nat} (a : Assign n) (key : Fin n) (d : Demand)
    (ok : Compatible a) : Compatible (putInput a key d) := by
  intro i c k p h
  by_cases same : i = key
  · simp [putInput, same] at h ⊢
    exact coversAny d c k p h
  · simp [putInput, same] at h ⊢
    exact ok i c k p h

/-- Align the symbolic namespace with a direct introduction derivation.
Bound slots retain their assigned input; the sole ambient signature
occurrence may instantiate in the signature bank independently of them. -/
private theorem emit_exact_model {n bank : Nat} {enums : List EnumDecl}
    {real : List Binding} {expr : Expr} {out : MonoTy}
    (d : Direct enums real expr out) (ctx : List (Slot n)) (next : Nat)
    (a₀ : Assign n) (good₀ : Compatible a₀) (aligned : ctx.map (Slot.binding a₀) = real)
    (scope : Scoped ctx bank next) (bankRoom : bank ≤ next)
    (cap : next + binderCount expr ≤ n) :
    ∃ body a, emit ctx next expr = some body ∧ Compatible a ∧
      ctx.map (Slot.binding a) = real ∧ body.subst a = out := by
  induction d generalizing ctx next a₀ with
  | @var real index binding out lookup checked =>
    rw [← aligned, List.getElem?_map] at lookup
    cases pos : ctx[index]? with
    | none => simp [pos] at lookup
    | some entry =>
      have same := Option.some.inj (show some (Slot.binding a₀ entry) = some binding from by simpa only [pos, Option.map_some] using lookup)
      subst binding
      have scopeEntry := scope entry (List.mem_of_getElem? pos)
      cases entry with
      | bound key =>
        cases checked with
        | parameter ready =>
          let chosen : Assign n := fun p i => match p with
            | .demand => a₀ .demand i
            | .producer => if i = key then out else a₀ .producer i
          refine ⟨.param key, chosen, by simp [emit, pos], ?_, ?_, ?_⟩
          · intro i c k q h
            by_cases same : i = key
            · subst i
              exact ready c k q (by simpa [chosen] using h)
            · exact good₀ i c k q (by simpa [chosen, same] using h)
          · rw [← aligned]
            apply List.map_congr_left
            intro slot _
            cases slot <;> rfl
          · simp [Ty.subst, chosen]
      | signature sig =>
        cases checked with
        | signature inst =>
          have sigBank : sig.parameters ≤ bank := scopeEntry
          have room : sig.parameters ≤ n := by omega
          obtain ⟨wanted, coherent, _, equal⟩ := inst
          let chosen : Assign n := fun p i =>
            if small : i.val < sig.parameters then wanted p ⟨i.val, small⟩ else a₀ p i
          refine ⟨signatureBody sig room, chosen, by simp [emit, pos, room], ?_, ?_, ?_⟩
          · intro i c k q h
            by_cases small : i.val < sig.parameters
            · simp [chosen, small] at h ⊢
              exact coherent ⟨i.val, small⟩ c k q h
            · simp [chosen, small] at h ⊢
              exact good₀ i c k q h
          · rw [← aligned]
            apply List.map_congr_left
            intro slot hslot
            cases slot with
            | signature => rfl
            | bound i =>
              have lower : bank ≤ i.val := (scope (.bound i) hslot).1
              have notSmall : ¬i.val < sig.parameters := by omega
              simp [Slot.binding, chosen, notSmall]
          · unfold signatureBody
            rw [Apply.subst_rename (Fin.castLE room) chosen (sig.body.toTy .producer)]
            have exactAssign : (fun (p : Polarity) (i : Fin sig.parameters) =>
                chosen p (Fin.castLE room i)) = wanted := by
              funext p i
              simp [chosen, Fin.castLE, i.isLt]
            rw [exactAssign]
            exact equal
  | @lit real v =>
    refine ⟨literalBody v, a₀, rfl, good₀, aligned, ?_⟩
    cases v <;> rfl
  | @lam real input e t inner ih =>
    have room : next < n := by simp [binderCount] at cap; omega
    let key : Fin n := ⟨next, room⟩
    let outer := putInput a₀ key input
    have old : ctx.map (Slot.binding outer) = real := by
      rw [← aligned]
      apply List.map_congr_left
      intro slot hslot
      cases slot with
      | signature => rfl
      | bound i =>
        have hi : i.val < next := (scope (.bound i) hslot).2
        have different : i ≠ key := by
          intro equal
          rw [equal] at hi
          exact (Nat.lt_irrefl next) hi
        simp [Slot.binding, outer, putInput, different]
    have nested : (.bound key :: ctx).map (Slot.binding outer) = .parameter input :: real := by
      simp [outer, putInput, Slot.binding, old]
    have scope' : Scoped (.bound key :: ctx) bank (next+1) := by
      intro slot mem
      rcases List.mem_cons.mp mem with equal | tail
      · subst slot
        exact ⟨bankRoom, Nat.lt_succ_self _⟩
      · have before := scope slot tail
        cases slot with
        | signature => exact before
        | bound i => exact ⟨before.1, Nat.lt_trans before.2 (Nat.lt_succ_self _)⟩
    have cap' : next + 1 + binderCount e ≤ n := by simp [binderCount] at cap; omega
    obtain ⟨body, model, compiled, compatible, modelCtx, bodyModel⟩ :=
      ih (.bound key :: ctx) (next+1) outer (putInputGood _ _ _ good₀) nested scope'
        (Nat.le_trans bankRoom (Nat.le_succ _)) cap'
    have projected : model .demand key = input ∧ ctx.map (Slot.binding model) = real := by
      simpa [Slot.binding] using modelCtx
    refine ⟨.arrow (.param key) body, model, ?_, compatible, projected.2, ?_⟩
    · simp [emit, room, ← show key = ⟨next, room⟩ from rfl, compiled]
    · simp [Ty.subst, Polarity.flip, projected.1, bodyModel]

theorem compile_principal (env : Env) (expr : Expr) (out : MonoTy)
    (supported : IntroForm expr) (typed : Typing env expr out) :
    ∃ result instanceType, compile env expr = some result ∧
      result.Instance instanceType ∧ Subtype instanceType out := by
  obtain ⟨canon, direct, lower⟩ := normalize typed supported
  let bank := signatureCapacity env.locals
  let n := bank + binderCount expr
  let ctx : List (Slot n) := env.locals.map Slot.signature
  let a₀ : Assign n := fun _ _ => .any
  have wellScoped : Scoped ctx bank bank := by
    intro slot h
    obtain ⟨sig, mem, rfl⟩ := List.mem_map.mp h
    exact le_signatureCapacity sig mem
  have startAlign : ctx.map (Slot.binding a₀) = env.locals.map Binding.signature := by
    simp [ctx, Slot.binding, List.map_map, Function.comp_def]
  obtain ⟨body, a, result, good, _, model⟩ :=
    emit_exact_model direct ctx bank a₀ anyCompatible startAlign wellScoped (Nat.le_refl _) (Nat.le_refl n)
  refine ⟨⟨n,[],body⟩,canon,?_,⟨a,good,by simp,model⟩,lower⟩
  change (emit ctx bank expr).map (fun b => (⟨n, [], b⟩ : Scheme)) = some ⟨n, [], body⟩
  simp only [result, Option.map_some]

theorem inferFast_principal_on_intro (env : Env) (expr : Expr) (out : MonoTy)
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

theorem infer_principal_on_intro (env : Env) (expr : Expr) (out : MonoTy)
    (supported : IntroForm expr) (typed : Typing env expr out) :
    ∃ result instanceType, Impl.infer env expr = .ok result ∧
      result.Instance instanceType ∧ Subtype instanceType out := by
  obtain ⟨scheme,ty,fast,inst,lower⟩ := inferFast_principal_on_intro env expr out supported typed
  exact ⟨scheme,ty,Impl.keepBase env expr scheme (by simp [Impl.inferBase,fast]),inst,lower⟩

end Yulang.Goal.IntroPrincipal
