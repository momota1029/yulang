import Fresh.IntervalWhereSize

/-! First-order matching of all unnamed inputs at once. Rebuilding the
    entire head checks names, arity, and equality at repeated variables. -/
namespace Fresh.Interval.Where
open Named (Term Value eval)
open Scc.Constrained (vars vars_exact)

abbrev Bindings := List (Nat × Value)

def gather : Term → Value → Bindings
  | .var i, x => [(i,x)]
  | .app _ a, .app _ b => gather a b
  | .arr a b, .arr x y => gather a x ++ gather b y
  | _, _ => []

def collect : List Term → List Value → Bindings
  | a :: as, b :: bs => gather a b ++ collect as bs
  | _, _ => []

def lookup (i : Nat) : Bindings → Option Value
  | [] => none
  | (j,x) :: xs => if j = i then some x else lookup i xs

theorem gather_exact (σ t i u) :
    (i,u) ∈ gather t (eval σ t) ↔ i ∈ vars t ∧ u = σ i := by
  induction t with
  | var j =>
    simp only [eval,gather,List.mem_singleton,Prod.mk.injEq,vars]
    by_cases e : i = j <;> simp [e]
  | arr a b ha hb => simp [eval,gather,vars,ha,hb,or_and_right]
  | app _ _ ih => exact ih
  | _ => simp [gather,vars]

theorem collect_exact (σ ts i u) :
    (i,u) ∈ collect ts (ts.map (eval σ)) ↔ i ∈ ts.flatMap vars ∧ u = σ i := by
  induction ts with
  | nil => simp [collect]
  | cons t ts ih =>
    simp only [List.map_cons,collect,List.mem_append,gather_exact,ih,
      List.flatMap_cons,or_and_right]

theorem lookup_exact {i u xs} (hit : (i,u) ∈ xs)
    (same : ∀ v, (i,v) ∈ xs → v = u) : lookup i xs = some u := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨j,x⟩ := pair
    by_cases e : j = i
    · subst j
      rw [lookup,ite_eq_left rfl,same x List.mem_cons_self]
    · rw [lookup,ite_eq_right e]
      exact ih (by simpa [Ne.symm e] using hit) (fun v h => same v (List.mem_cons_of_mem _ h))

namespace Pattern

def env (p : Pattern) (g : Goal) : Named.Env := fun i =>
  (lookup i (collect p.args g.args)).getD .any

def Matches (p : Pattern) (g : Goal) := ∃ σ, p.apply σ = g

def accepts (p : Pattern) (g : Goal) := decide (p.apply (p.env g) = g)

theorem recover {p : Pattern} {σ g} (hit : p.apply σ = g) (i) (m : i ∈ p.variables) :
    p.env g i = σ i := by
  subst g
  have e := lookup_exact ((collect_exact σ p.args i _).mpr ⟨m,rfl⟩)
    (fun v h => ((collect_exact _ _ _ _).mp h).2)
  simp only [env,apply,e,Option.getD_some]

theorem agree {p : Pattern} {σ τ : Named.Env}
    (same : ∀ i ∈ p.variables, σ i = τ i) : p.apply σ = p.apply τ := by
  unfold apply
  congr 1
  exact List.map_congr_left fun t m => vars_exact t fun i h =>
    same i (List.mem_flatMap.mpr ⟨t,m,h⟩)

theorem canonical {p g} (h : Matches p g) : p.apply (p.env g) = g := by
  obtain ⟨σ,e⟩ := h
  exact (agree (recover e)).trans e

theorem accepts_exact (p g) : accepts p g = true ↔ Matches p g := by
  rw [accepts,decide_eq_true_eq]
  exact ⟨fun e => ⟨_,e⟩,canonical⟩

end Pattern
end Fresh.Interval.Where
