import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Intro

/-- A symbolic lexical slot. A lookup uses the original de Bruijn index. -/
inductive Slot (n : Nat) where
  | bound (index : Fin n)
  | signature (value : Signature)

def Slot.binding {n : Nat}
    (assign : (p : Polarity) → Fin n → Ty Empty p) : Slot n → Binding
  | .bound i => .parameter (assign .demand i)
  | .signature s => .signature s

abbrev Compatible {n : Nat} (assign : (p : Polarity) → Fin n → Ty Empty p) : Prop :=
  ∀ i casts depth probe,
    Probe.holdsAt casts depth (assign .producer i) probe →
    Probe.holdsAt casts depth (assign .demand i) probe

def literalBody {α : Type} : Literal → Ty α .producer
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

def signatureBody {n : Nat} (sig : Signature) (room : sig.parameters ≤ n) :
    Ty (Fin n) .producer :=
  (sig.body.toTy .producer).subst (fun _ i => .param (Fin.castLE room i))

/-- The current introduction cases of the source recursion. The signature bank
is below `next`; each introduced binder occupies its own slot above the bank.
Each of these expressions has at most one variable leaf. Branching expressions
will need a per-occurrence fresh block for signature instantiations. -/
def emit {n : Nat} (ctx : List (Slot n)) (next : Nat) :
    Expr → Option (Ty (Fin n) .producer)
  | .lit l => some (literalBody l)
  | .var index =>
    match ctx[index]? with
    | some (.bound j) => some (.param j)
    | some (.signature s) =>
      if h : s.parameters ≤ n then some (signatureBody s h) else none
    | none => none
  | .lam body =>
    if h : next < n then
      (emit (.bound ⟨next, h⟩ :: ctx) (next + 1) body).map
        (.arrow (.param ⟨next, h⟩))
    else none
  | _ => none

def binderCount : Expr → Nat
  | .lam body => binderCount body + 1
  | _ => 0

def signatureCapacity : List Signature → Nat
  | [] => 0
  | s::ss => max s.parameters (signatureCapacity ss)

theorem le_signatureCapacity {locals : List Signature} (s : Signature) (h : s ∈ locals) :
    s.parameters ≤ signatureCapacity locals := by
  induction locals with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with equal | tail
    · subst a
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

def compile (env : Env) (expr : Expr) : Option Scheme :=
  let bank := signatureCapacity env.locals
  let n := bank + binderCount expr
  (emit (n := n) (env.locals.map Slot.signature) bank expr).map (fun body => ⟨n, [], body⟩)

theorem subst_comp {α β γ : Type} (first : (p : Polarity) → α → Ty β p)
    (last : (p : Polarity) → β → Ty γ p) {p : Polarity} (t : Ty α p) :
    (t.subst first).subst last = t.subst (fun q a => (first q a).subst last) := by
  apply Ty.rec (motive_1 := fun _ u =>
    (u.subst first).subst last = u.subst (fun q a => (first q a).subst last))
    (motive_2 := fun _ u =>
      (u.subst first).subst last = u.subst (fun q a => (first q a).subst last))
    (t := t)
  all_goals intros <;> simp_all only [Ty.subst, RecordTy.subst]

theorem signatureBody_instance {n : Nat} (sig : Signature) (room : sig.parameters ≤ n)
    (a : (p : Polarity) → Fin n → Ty Empty p) (good : Compatible a) :
    Signature.Instance sig ((signatureBody sig room).subst a) := by
  refine ⟨fun p i => a p (Fin.castLE room i), ?_, ?_, ?_⟩
  · intro i
    exact good (Fin.castLE room i)
  · simp
  · simpa only [signatureBody, Ty.subst] using
      (subst_comp (fun _ i => .param (Fin.castLE room i)) a (sig.body.toTy .producer)).symm

theorem emit_sound {n : Nat} (enums : List EnumDecl)
    (a : (p : Polarity) → Fin n → Ty Empty p) (good : Compatible a)
    (expr : Expr) (ctx : List (Slot n)) (next : Nat) (body : Ty (Fin n) .producer)
    (hit : emit ctx next expr = some body) :
    LocalTyping enums (ctx.map (Slot.binding a)) expr (body.subst a) := by
  revert ctx next body
  apply Expr.rec (motive_1 := fun e =>
    ∀ (ctx : List (Slot n)) (next : Nat) (body : Ty (Fin n) .producer),
      emit ctx next e = some body →
      LocalTyping enums (ctx.map (Slot.binding a)) e (body.subst a))
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case var =>
    intro index ctx next body hit
    cases lookup : ctx[index]? with
    | none => simp [emit, lookup] at hit
    | some slot =>
      cases slot with
      | bound i =>
        simp [emit, lookup] at hit
        subst body
        apply LocalTyping.var (binding := .parameter (a .demand i))
        · simp [lookup, Slot.binding]
        · exact BindingTyping.parameter (good i)
      | signature sig =>
        by_cases room : sig.parameters ≤ n
        · simp [emit, lookup, room] at hit
          subst body
          apply LocalTyping.var (binding := .signature sig)
          · simp [lookup, Slot.binding]
          · exact BindingTyping.signature (signatureBody_instance sig room a good)
        · simp [emit, lookup, room] at hit
  case lit =>
    intro v ctx next body hit
    simp [emit] at hit
    subst body
    cases v <;> exact LocalTyping.lit
  case lam =>
    intro expr ih ctx next body hit
    by_cases room : next < n
    · cases sub : emit (.bound ⟨next, room⟩ :: ctx) (next + 1) expr with
      | none => simp [emit, room, sub] at hit
      | some result =>
        simp [emit, room, sub] at hit
        subst body
        exact LocalTyping.lam (ih _ _ _ sub)
    · simp [emit, room] at hit
  case app => intros; simp [emit] at *
  case letE => intros; simp [emit] at *
  case record => intros; simp [emit] at *
  case field => intros; simp [emit] at *
  case ctor => intros; simp [emit] at *
  case caseE => intros; simp [emit] at *

theorem anyCompatible {n : Nat} : Compatible (fun _ (_ : Fin n) => .any) := by
  intro i casts depth probe h
  cases depth <;> cases probe <;> exact h

theorem compile_returns (env : Env) (expr : Expr) (scheme : Scheme)
    (hit : compile env expr = some scheme) :
    (∃ ty, scheme.Instance ty) ∧
      ∀ ty, scheme.Instance ty → Typing env expr ty := by
  unfold compile at hit
  cases h : emit (n := signatureCapacity env.locals + binderCount expr)
      (env.locals.map Slot.signature) (signatureCapacity env.locals) expr with
  | none => simp [h] at hit
  | some body =>
    simp [h] at hit
    subst scheme
    constructor
    · refine ⟨body.subst (fun _ _ => .any), fun _ _ => .any, anyCompatible, ?_, rfl⟩
      simp
    · intro ty inst
      obtain ⟨a, good, _, rfl⟩ := inst
      have checked := emit_sound env.enums a good expr _ _ _ h
      simpa [Typing, Slot.binding, List.map_map, Function.comp_def] using checked

end Yulang.Goal.Intro
