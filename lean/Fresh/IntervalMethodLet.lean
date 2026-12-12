import Fresh.IntervalMethodScc

/-!
An exported function can occur any number of times in a LetPoly
expression. Instantiation sees only the saved scheme. In particular,
no call-site substitution has access to a method registry.
-/
namespace Fresh.Interval.Method
open Named (Value)
open LetPoly (Formula Offers Entry)

def Export.body (x : Export) (d : Center.Declarations) (Γ : List Entry) (e : LetPoly.Expr) :=
  LetPoly.valueLet x.scheme (LetPoly.generate d (x.scheme :: Γ.map Entry.emit) e)

def Export.check (x : Export) (d : Center.Declarations) (Γ : List Entry)
    (e : LetPoly.Expr) (req : Center.System) := LetPoly.query d (x.body d Γ e) req

namespace Block

def LetTyping (p : Block) (b : Binding) (Γ : List Entry) (e : LetPoly.Expr)
    (ρ : Named.Env) (t : Value) :=
  (∃ a, p.Instance b ρ a) ∧
    LetPoly.Typing p.variance (p.Instance b ρ :: LetPoly.context p.variance Γ ρ) e t

def inferLet (p : Block) (b : Binding) (Γ : List Entry) (e : LetPoly.Expr) : Option Formula :=
  (p.infer b).bind fun x =>
    LetPoly.generalize p.variance (x.body p.variance Γ e)

variable {p : Block} {b : Binding} {x : Export} {G : Components.Graph}
  {Γ : List Entry} {e : LetPoly.Expr}

theorem body_exact (h : p.exportAt G b = some x) (Γ e ρ t) :
    Offers (x.body p.variance Γ e) p.variance ρ t ↔ p.LetTyping b Γ e ρ t := by
  have context :
      LetPoly.interpret p.variance (x.scheme :: Γ.map Entry.emit) ρ =
      p.Instance b ρ :: LetPoly.context p.variance Γ ρ := by
    rw [← LetPoly.context_exact]
    simp only [LetPoly.interpret,List.map_cons,List.cons.injEq,and_true]
    funext a; exact propext (export_exact h _ _)
  simp only [Export.body,LetPoly.valueLet_exact,export_exact h,LetPoly.generate_exact,context,LetTyping]

theorem let_principal (p : Block) (b Γ e ρ t) :
    (∃ q, p.inferLet b Γ e = some q ∧ Offers q p.variance ρ t) ↔
      p.LetTyping b Γ e ρ t := by
  constructor
  · rintro ⟨q,h,o⟩
    obtain ⟨x,hx,run⟩ := Option.bind_eq_some_iff.mp h
    exact (body_exact hx _ _ _ _).mp ((exists_congr fun _ =>
      LetPoly.generalize_exact run _).mp o)
  · intro ty
    obtain ⟨a,ins⟩ := ty.1
    obtain ⟨x,h,_⟩ := (p.principal b ρ a).mpr ins
    have o := (body_exact h _ _ _ _).mpr ty
    rw [inferLet,h,Option.bind_some]
    cases run : LetPoly.generalize p.variance (x.body p.variance Γ e) with
    | none =>
      obtain ⟨τ,ok⟩ := o
      exact False.elim ((LetPoly.generalize_rejection _ _).mp run ⟨_,ok⟩)
    | some q => exact ⟨q,rfl,(exists_congr fun _ => LetPoly.generalize_exact run _).mpr o⟩

theorem let_rejection (p : Block) (b Γ e) :
    p.inferLet b Γ e = none ↔ ¬ ∃ ρ t, p.LetTyping b Γ e ρ t := by
  constructor
  · rintro no ⟨ρ,t,h⟩
    obtain ⟨q,run,_⟩ := (p.let_principal _ _ _ _ _).mpr h
    rw [no] at run; contradiction
  · intro no
    cases h : p.inferLet b Γ e with
    | none => rfl
    | some q =>
      obtain ⟨x,hx,run⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out,ok,_⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨ρ,t,o⟩ := (LetPoly.split_sat _ _).mp ((Center.infer_exact _ _).mp ⟨out,ok⟩)
      exact False.elim (no ⟨ρ,t,(body_exact hx _ _ _ _).mp o⟩)

theorem check_sound (h : p.exportAt G b = some x) {req a}
    (run : x.check p.variance Γ e req = some a) :
    p.LetTyping b Γ e a.env a.ty ∧ Center.Satisfies p.variance req (LetPoly.push a.ty a.env) := by
  obtain ⟨σ,ok,rfl⟩ := Option.map_eq_some_iff.mp run
  have sat := Center.solve_sound ok
  let z := LetPoly.read σ
  have full : ((x.body p.variance Γ e).both (.free req)).Sat p.variance (LetPoly.push z.ty z.env) :=
    ⟨σ ∘ LetPoly.inner,by rw [LetPoly.read_exact]; exact sat⟩
  rw [LetPoly.Formula.both_exact,LetPoly.Formula.free_exact] at full
  exact ⟨(body_exact h _ _ _ _).mp full.1,full.2⟩

theorem check_exact (h : p.exportAt G b = some x) (Γ e req) :
    (∃ a, x.check p.variance Γ e req = some a) ↔
    ∃ ρ t, p.LetTyping b Γ e ρ t ∧ Center.Satisfies p.variance req (LetPoly.push t ρ) := by
  constructor
  · rintro ⟨a,ok⟩; exact ⟨a.env,a.ty,check_sound h ok⟩
  · rintro ⟨ρ,t,ty,m⟩
    have full := (LetPoly.Formula.both_exact (x.body p.variance Γ e) (.free req)
      p.variance (LetPoly.push t ρ)).mpr
        ⟨(body_exact h _ _ _ _).mpr ty,(LetPoly.Formula.free_exact _ _ _).mpr m⟩
    obtain ⟨τ,sat⟩ := full
    obtain ⟨σ,ok⟩ := (Center.solve_exact _ _).mpr ⟨_,sat⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩

end Block
end Fresh.Interval.Method
