import Goal.ClosedValues
import Goal.SharedMonoCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CapturedConstant

def abstraction (count : Nat) (leaf : Expr) : Expr :=
  match count with
  | 0 => leaf
  | k+1 => .lam (abstraction k leaf)

def split : Expr → Option (Nat × Nat)
  | .var i => some (0,i)
  | .lam body => (split body).map (fun (k,i) => (k+1,i))
  | _ => none
termination_by structural e => e

theorem split_exact (source : Expr) : ∀ k i, split source = some (k,i) →
    source = abstraction k (.var i) := by
  apply Expr.rec (motive_1 := fun e => ∀ k i, split e = some (k,i) → e = abstraction k (.var i))
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := source)
  all_goals try (intros; exact True.intro)
  case var =>
    intro atVar k i h
    simp [split] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  case lam =>
    intro term ih k i h
    cases spec : split term with
    | none => simp [split,spec] at h
    | some pair =>
      rcases pair with ⟨m,j⟩
      simp [split,spec] at h
      obtain ⟨rfl,rfl⟩ := h
      exact congrArg Expr.lam (ih m j spec)
  all_goals intros; simp [split] at *

def constantType {α : Type} (count : Nat) (leaf : Ty α .producer) : Ty α .producer :=
  match count with
  | 0 => leaf
  | k+1 => .arrow .any (constantType k leaf)

theorem constantSubst {α β : Type} (a : (p : Polarity) → α → Ty β p) (k : Nat) (t : Ty α .producer) :
    (constantType k t).subst a = constantType k (t.subst a) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constantType,Ty.subst,ih]

theorem raisedVariable (enums : List EnumDecl) (k : Nat) (ctx : List Binding)
    (i : Nat) (t : MonoTy) (read : LocalTyping enums ctx (.var i) t) :
    LocalTyping enums ctx (abstraction k (.var (k+i))) (constantType k t) := by
  induction k generalizing ctx i with
  | zero => simpa [abstraction,constantType] using read
  | succ k ih =>
    apply LocalTyping.lam (input := .any)
    have moved : LocalTyping enums (.parameter .any::ctx) (.var (i+1)) t :=
      AliasVariables.relocate read rfl
    simpa [abstraction,constantType, Nat.succ_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (.parameter .any::ctx) (i+1) moved

private theorem direct_capture (enums : List EnumDecl) (k : Nat) (ctx : List Binding) (i : Nat)
    (owner : Demand) (found : ctx[i]? = some (.parameter owner)) (actual : MonoTy)
    (typed : IntroPrincipal.Direct enums ctx (abstraction k (.var (k+i))) actual) :
    ∃ t : MonoTy,
      (∀ (c : CastTable) (d : Nat) (q : Probe), q.holdsAt c d t → q.holdsAt c d owner) ∧
        Subtype (constantType k t) actual := by
  induction k generalizing ctx i actual with
  | zero =>
    simp only [abstraction,Nat.zero_add] at typed
    cases typed with
    | var seen rule =>
      rw [found] at seen
      injection seen with eq
      subst eq
      cases rule with
      | parameter promised => exact ⟨actual,promised,Order.subtype_refl actual⟩
  | succ k ih =>
    change IntroPrincipal.Direct enums ctx (.lam (abstraction k (.var (k+1+i)))) actual at typed
    cases typed with
    | lam prior =>
      rename_i input residual
      have moved : (.parameter input::ctx)[i+1]? = some (.parameter owner) := found
      have shape : IntroPrincipal.Direct enums (.parameter input::ctx)
          (abstraction k (.var (k+(i+1)))) residual := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using prior
      obtain ⟨t,guarantee,low⟩ := ih _ _ moved _ shape
      refine ⟨t,guarantee,?_⟩
      exact Order.subtype_trans
        (FunctionOrder.arrow_domain _ (by intro d q h; cases d <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]))
        (FunctionOrder.arrow_result low input)

private theorem intro_chain (k i : Nat) : IntroPrincipal.IntroForm (abstraction k (.var i)) := by
  induction k with
  | zero => exact True.intro
  | succ k h => exact h

theorem captures (enums : List EnumDecl) (k : Nat) (ctx : List Binding) (i : Nat)
    (owner : Demand) (found : ctx[i]? = some (.parameter owner)) (actual : MonoTy)
    (typed : LocalTyping enums ctx (abstraction k (.var (k+i))) actual) :
    ∃ t : MonoTy,
      (∀ (c : CastTable) (d : Nat) (q : Probe), q.holdsAt c d t → q.holdsAt c d owner) ∧
        Subtype (constantType k t) actual := by
  obtain ⟨root,form,lower⟩ := IntroPrincipal.normalize typed (intro_chain k (k+i))
  obtain ⟨t,guarantee,sub⟩ := direct_capture enums k ctx i owner found root form
  exact ⟨t,guarantee,Order.subtype_trans sub lower⟩

private def DemandOrigin (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .demand,d =>
    match e with
    | .lam _ => ∃ v : MonoTy, LocalTyping enums ctx e v ∧ Accepts CastTable.empty v d
    | _ => True
  | .producer,_ => True

theorem negative_origin {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (h : LocalTyping enums ctx e t) : DemandOrigin enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun ctx e {_} t _ => DemandOrigin enums ctx e t)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  case var => intro mode; cases mode <;> intros <;> exact True.intro
  case letValue => intro mode; cases mode <;> intros <;> exact True.intro
  case letMono => intro mode; cases mode <;> intros <;> exact True.intro
  case field => intro mode; cases mode <;> intros <;> exact True.intro
  case check =>
    intro ctx term produced needed original h _
    cases term <;> try exact True.intro
    exact ⟨produced,original,h⟩

theorem captures_demand (enums : List EnumDecl) (k : Nat) (positive : 0<k)
    (ctx : List Binding) (i : Nat) (owner : Demand) (found : ctx[i]? = some (.parameter owner))
    (actual : Demand) (typed : LocalTyping enums ctx (abstraction k (.var (k+i))) actual) :
    ∃ t : MonoTy,
      (∀ (c : CastTable) (d : Nat) (q : Probe), q.holdsAt c d t → q.holdsAt c d owner) ∧
        Accepts CastTable.empty (constantType k t) actual := by
  have reduced := negative_origin typed
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨root,producer,acceptable⟩ := reduced
    obtain ⟨t,guarantee,below⟩ := captures enums (k+1) ctx i owner found root producer
    exact ⟨t,guarantee,below CastTable.empty actual acceptable⟩

end Yulang.Goal.CapturedConstant
