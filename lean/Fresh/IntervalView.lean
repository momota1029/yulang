import Fresh.IntervalCenterSolver

/-!
Expose common constructors of interval endpoints without selecting
a point. This is a view on open syntax: a variable or mismatched
head leaves both original endpoints in place.
-/
namespace Fresh.Interval.Center
open Named (Term Value eval)

inductive View where
  | leaf (locked : Bool) (lo hi : Term)
  | app (k : String) (arg : View)
  | arr (domain result : View)
  deriving Repr

/-- A locked position compares actual arguments of an invariant
    constructor. A free position is a genuine interval. -/
def Between (d : Declarations) (locked : Bool) (lo x hi : Value) :=
  if locked then lo = x ∧ x = hi else Le d lo x ∧ Le d x hi

def Matches (d : Declarations) (ρ : Named.Env) : View → Value → Prop
  | .leaf lock a b, t => Between d lock (eval ρ a) t (eval ρ b)
  | .app k arg, t => ∃ x, t = .app k x ∧ Matches d ρ arg x
  | .arr dom res, t => ∃ x y, t = .arr x y ∧ Matches d ρ dom x ∧ Matches d ρ res y

def view (d : Declarations) (lock : Bool) : Term → Term → View
  | .app k a, .app l b =>
    if k = l then .app k (match d k with
      | .covariant => view d lock a b
      | .contravariant => view d lock b a
      | .invariant => view d true a b)
    else .leaf lock (.app k a) (.app l b)
  | .arr a b, .arr c e => .arr (view d lock c a) (view d lock b e)
  | a, b => .leaf lock a b
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp <;> omega

theorem app_between (d lock k a b t) :
    Between d lock (.app k a) t (.app k b) ↔
      ∃ x, t = .app k x ∧ match d k with
        | .covariant => Between d lock a x b
        | .contravariant => Between d lock b x a
        | .invariant => Between d true a x b := by
  cases t <;> cases lock <;> cases h : d k <;>
    simp [Between,Le,h,and_assoc]
  all_goals
    rename_i j x
    by_cases eq : k = j
    · subst j; simp [h,and_comm,eq_comm]
    · simp [eq,Ne.symm eq]

theorem arr_between (d lock a b c e t) :
    Between d lock (.arr a b) t (.arr c e) ↔
      ∃ x y, t = .arr x y ∧ Between d lock c x a ∧ Between d lock b y e := by
  cases t <;> cases lock <;> simp [Between,Le,and_assoc]
  all_goals simp only [and_left_comm,eq_comm]

theorem view_exact (d lock a b ρ t) :
    Matches d ρ (view d lock a b) t ↔ Between d lock (eval ρ a) t (eval ρ b) := by
  induction lock,a,b using view.induct generalizing t with
  | case1 lock a k b => cases e : d k <;> simp [view,Matches,eval,app_between, *]
  | case2 => simp [view,Matches,eval, *]
  | case3 => simp [view,Matches,eval,arr_between, *]
  | case4 => rw [view,Matches] <;> assumption

/-- All pairs, including cross pairs created by a merge, are views
    of the same actual type. One-sided bounds remain in Holds. -/
theorem views_exact (d ρ i) {lo hi : List Term} (lower : lo ≠ []) (upper : hi ≠ []) :
    (∀ a ∈ lo, ∀ b ∈ hi, Matches d ρ (view d false a b) (ρ i)) ↔ Holds d ρ i lo hi := by
  simp only [view_exact,Between,Bool.false_eq_true,↓reduceIte]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ lower
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ upper
  exact ⟨fun h => ⟨fun a ha => (h a ha y hy).1,fun b hb => (h x hx b hb).2⟩,
    fun h a ha b hb => ⟨h.1 a ha,h.2 b hb⟩⟩

end Fresh.Interval.Center
