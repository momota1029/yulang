import Yulang.GeneralDeclarativeI65I74G21DeclaredErasedGraph538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Parameter Registry Declaration)
open CommonRecursiveNominalIntervals (Endpoint ContextDerives ArgumentRel ContextArgumentsRel
  effectiveParameter effectiveVariance childContext)
open Core.PresenceGeneration (Comp)
open CommonRoleGraphBisimulation (observe View)

theorem exact_declared_point_argument_comparison_is_ordered_after_ignoring_only_unused538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (m : Nat → Comp Common.model) (d : Nat)
    (valueAt : Fin n → Endpoint Nat)
    (eqLaw : ∀ (ctx : Bool) i j, (g i).kind = .value → (g j).kind = .value →
      (ContextDerives reg m ctx (valueAt i) (valueAt j) ↔
        observe (erasedDeclaredGraph538 g reg) d i = observe (erasedDeclaredGraph538 g reg) d j))
    (ctx : Bool) (decl : Declaration) (a b : List (Kind × Fin n))
    (kindA : a.map Prod.fst = decl.map Parameter.kind)
    (kindB : b.map Prod.fst = decl.map Parameter.kind)
    (supportA : ∀ e ∈ a, (g e.2).kind = e.1)
    (supportB : ∀ e ∈ b, (g e.2).kind = e.1) :
    ContextArgumentsRel (ContextDerives reg m) m ctx decl
      (a.map (quoteSortedEdge538 valueAt)) (b.map (quoteSortedEdge538 valueAt)) ↔
    (keptDeclaredChildren538 decl a).map (observe (erasedDeclaredGraph538 g reg) d) =
      (keptDeclaredChildren538 decl b).map (observe (erasedDeclaredGraph538 g reg) d) := by
  induction decl generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [ContextArgumentsRel,keptDeclaredChildren538]
  | cons p ps ih =>
    cases a with
    | nil => simp at kindA
    | cons a as =>
      cases b with
      | nil => simp at kindB
      | cons b bs =>
        rcases p with ⟨k,var⟩
        rcases a with ⟨ka,i⟩
        rcases b with ⟨kb,j⟩
        simp only [List.map_cons,List.cons.injEq] at kindA kindB
        obtain ⟨kaEq,tailA⟩ := kindA
        obtain ⟨kbEq,tailB⟩ := kindB
        subst ka
        subst kb
        have sortedI : (g i).kind = k := supportA (k,i) (by simp)
        have sortedJ : (g j).kind = k := supportB (k,j) (by simp)
        have tail := ih as bs tailA tailB (fun e he => supportA e (by simp [he]))
          (fun e he => supportB e (by simp [he]))
        cases k with
        | value =>
          have forward (b : Bool) := eqLaw b i j sortedI sortedJ
          have backward (b : Bool) := eqLaw b j i sortedJ sortedI
          have reflI (b : Bool) := (eqLaw b i i sortedI sortedI).mpr rfl
          have reflJ (b : Bool) := (eqLaw b j j sortedJ sortedJ).mpr rfl
          cases ctx <;> cases var <;>
            simp [ContextArgumentsRel,ArgumentRel,keptDeclaredChildren538,quoteSortedEdge538,
              effectiveParameter,effectiveVariance,childContext,tail,forward,backward,reflI,reflJ,
              CommonRecursiveNominalIntervals.Bounds.lower,CommonRecursiveNominalIntervals.Bounds.upper,eq_comm]
        | row =>
          have same := closed_rows_always_have_the_same_declared_erased_observation538 (reg:=reg) closed sortedI sortedJ d
          cases ctx <;> cases var <;>
            simp [ContextArgumentsRel,ArgumentRel,keptDeclaredChildren538,quoteSortedEdge538,
              effectiveParameter,effectiveVariance,tail,same,Common.rowLe_refl,
              CommonRecursiveNominalIntervals.Bounds.lower,CommonRecursiveNominalIntervals.Bounds.upper]

end Yulang.G21OriginalKind535
