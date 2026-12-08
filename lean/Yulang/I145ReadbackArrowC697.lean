import Yulang.I145LexicalReadbackC697
import Yulang.I145ActualCodeComparisonC696

/-! Eliminate the *actual* generic application's existential witnesses,
using independently compiled children.  A fixed arrow and a parametric
arrow have separate, reusable rules; neither rule inspects source shape. -/
namespace Yulang.I145.C697.Arrow

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I144.C693.GenericFamily
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

def evalRows (row : Common.Row) (c : Computation) : Computation :=
  (c.1,Common.rowJoin row c.2)

def fnValue (domain result : Computation) (row : Common.Row) : Computation :=
  (Comp.arrow Common.model domain result,row)

def readApp (f x out : Computation) : Prop :=
  ∃ dom res row, Comp.le Common.model f (fnValue dom res row) ∧
    Comp.le Common.model x dom ∧ Comp.le Common.model (evalRows row res) out

theorem arrow_le (a b c d : Computation) (row other : Common.Row) :
    Comp.le Common.model (fnValue a b row) (fnValue c d other) ↔
    Comp.le Common.model c a ∧ Comp.le Common.model b d ∧ Common.rowLe row other := by
  constructor
  · intro h
    obtain ⟨tyDom,rowDom,tyOut,rowOut⟩ :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h.1
    exact ⟨⟨tyDom,rowDom⟩,⟨tyOut,rowOut⟩,h.2⟩
  · rintro ⟨u,v,w⟩
    exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨u.1,u.2,v.1,v.2⟩,w⟩

theorem rows_mono {r s : Common.Row} {a b : Computation}
    (row : Common.rowLe r s) (sub : Comp.le Common.model a b) :
    Comp.le Common.model (evalRows r a) (evalRows s b) :=
  ⟨sub.1,fun j h => h.elim (fun mem => .inl (row j mem)) (fun mem => .inr (sub.2 j mem))⟩

theorem fixed_function (a b x o : Computation) (ρ : Common.Row) :
    readApp (fnValue a b ρ) x o ↔
    Comp.le Common.model x a ∧ Comp.le Common.model (evalRows ρ b) o := by
  constructor
  · rintro ⟨domain,res,row,fn,arg,target⟩
    obtain ⟨contra,co,eff⟩ := (arrow_le _ _ _ _ _ _).mp fn
    exact ⟨le_trans _ _ _ arg contra,le_trans _ _ _ (rows_mono eff co) target⟩
  · rintro ⟨arg,goal⟩
    exact ⟨a,b,ρ,comp_refl _,arg,goal⟩

theorem parameter_at_argument (body : Computation → Computation)
    (mono : ∀ {a b}, Comp.le Common.model a b → Comp.le Common.model (body a) (body b))
    (x o : Computation) (ρ : Common.Row) :
    (∃ a, readApp (fnValue a (body a) ρ) x o) ↔
      Comp.le Common.model (evalRows ρ (body x)) o := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨arg,goal⟩ := (fixed_function _ _ _ _ _).mp h
    exact le_trans _ _ _ (rows_mono (Common.rowLe_refl _) (mono arg)) goal
  · intro h
    exact ⟨x,(fixed_function _ _ _ _ _).mpr ⟨comp_refl _,h⟩⟩

section Actual
variable {n s : Nat} {E : Type} {table : List (Decl n)}
variable {Γ : Decoder n s E} {a f : CommonEffectRecursiveSource.Expr s}

theorem actual_app_choices (fn : Packet table E Γ f) (arg : Packet table E Γ a)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    (∃ w, (app fn arg).check v e w ∧ Comp.le Common.model ((app fn arg).read v e w) out) ↔
      ∃ pf px, fn.check v e pf ∧ arg.check v e px ∧
        readApp (fn.read v e pf) (arg.read v e px) out := by
  constructor
  · rintro ⟨⟨pf,px,dom,res,row⟩,⟨⟨hf,hx⟩,hb,hp⟩,to⟩
    exact ⟨pf,px,hf,hx,dom,res,row,hb,hp,to⟩
  · rintro ⟨pf,px,hf,hx,dom,res,row,hb,hp,to⟩
    exact ⟨⟨pf,px,dom,res,row⟩,⟨⟨hf,hx⟩,hb,hp⟩,to⟩

/-- When the already compiled function really reads a fixed arrow, the
generic application's domain, result and immediate-row search can be
eliminated without restricting the argument packet or source environment. -/
theorem actual_fixed_arrow (fn : Packet table E Γ f) (arg : Packet table E Γ a)
    (v : Fin n → Common.Ty) (e : E) (out : Computation)
    (dom ret : fn.Param → Computation) (eff : fn.Param → Common.Row)
    (read : ∀ p, fn.read v e p = fnValue (dom p) (ret p) (eff p)) :
    Typing (semantics table v) (Γ v e) (.app f a) out ↔
      ∃ pf px, fn.check v e pf ∧ arg.check v e px ∧
        Comp.le Common.model (arg.read v e px) (dom pf) ∧
        Comp.le Common.model (evalRows (eff pf) (ret pf)) out := by
  rw [(app fn arg).exact, actual_app_choices]
  simp only [read,fixed_function]

end Actual
end Yulang.I145.C697.Arrow
