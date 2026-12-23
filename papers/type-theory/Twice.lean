import Yulang.InfiniteOperationalCorrespondence
import Yulang.StructuralDecisions
import Yulang.RecursiveRowGraph
import Yulang.Certified
import Yulang.CyclicRows
import Yulang.RowTransportNormalForm
import Fresh.EffectState
import Fresh.IntervalLetSolver

/- The open body f (f x), with x at index 0 and a monomorphic f at index 1.
   No elaboration, runtime assumption or model of the Koka compiler is used. -/
namespace Twice

open Yulang
open Yulang.InfiniteOperationalCorrespondence
open Yulang.InfiniteRowHygiene (Included emptyRow joinRow)
open Yulang.Inference (Comp CompTerm extend)
open Yulang.RecursiveEffects (Expr Scheme EnvRel BindingLookup Typing principal principal_exact)
open Yulang.StructuralBase (Ty)

variable {n : Nat} {K : Type}

abbrev Below (a b : CoreComp n K) := Comp.le (Model n K) a b
abbrev fn (d b : CoreComp n K) : CoreComp n K :=
  (.arrow d.1 d.2 b.1 b.2, emptyRow)

private theorem refl (a : CoreComp n K) : Below a a :=
  ⟨StructuralBase.Subtype.refl _, fun _ h => h⟩

private theorem chain {a b c : CoreComp n K} (ab : Below a b) (bc : Below b c) :
    Below a c := ⟨StructuralBase.Subtype.trans ab.1 bc.1, fun o h => bc.2 o (ab.2 o h)⟩

private theorem invert {d b i o : CoreComp n K}
    (h : StructuralBase.Subtype Included (fn d b).1 (fn i o).1) :
    Below i d ∧ Below b o := by
  have trans : ∀ {a b c : RecursiveRows.SetRow n K}, Included a b → Included b c → Included a c :=
    fun ab bc x hx => bc x (ab x hx)
  cases d; cases b; cases i; cases o
  cases StructuralDecisions.Comparison.complete (leRow := Included) trans h with
  | refl => exact ⟨refl _, refl _⟩
  | arrow input ri output ro => exact ⟨⟨input.sound, ri⟩, ⟨output.sound, ro⟩⟩
  | record shape => cases shape

abbrev ctx (x d b : CoreComp n K) : List (CoreBinding n K) :=
  [.mono x, .mono (fn d b)]

/-- Invert one application, using the argument's own typing relation. -/
private theorem app {x d b r : CoreComp n K} {e : Expr K K (Fin n)} :
    CoreTyping (ctx x d b) (.app (.var 1) e) r ↔
      (∃ i, CoreTyping (ctx x d b) e i ∧ Below i d) ∧ Below b r := by
  have funVar (a : CoreComp n K) : CoreTyping (ctx x d b) (.var 1) a ↔ Below (fn d b) a := by
    refine (Typing.var_iff (Model n K) (rowView n K) (signatures n K) (ctx x d b) 1 a).trans ?_
    simp [ctx, BindingLookup, Below]
    exact RecursiveEffects.BindingTyping.mono_iff _ _ _ _ _
  refine (Typing.app_iff (Model n K) (rowView n K) (signatures n K) (ctx x d b) (.var 1) e r).trans ?_
  constructor
  · rintro ⟨i, o, ef, hf, he, hr⟩
    have f : Below (fn d b) ((fn i o).1, ef) := (funVar _).mp hf
    obtain ⟨hi, ho⟩ := invert (d := d) (b := b) (i := i) (o := o) f.1
    exact ⟨⟨i, he, hi⟩, chain ho ⟨hr.1, fun a h => hr.2 a (Or.inr h)⟩⟩
  · rintro ⟨⟨i, he, hi⟩, hr⟩
    refine ⟨i, b, emptyRow, ?_, he, ?_⟩
    · have f : Below (fn d b) (fn i b) :=
        ⟨StructuralBase.Subtype.arrow hi.1 hi.2 (.refl _) (fun _ h => h), fun _ h => h⟩
      exact (funVar _).mpr f
    · change Below (b.1, joinRow emptyRow b.2) r
      rw [empty_join]
      exact hr

def body : Expr K K (Fin n) := .app (.var 1) (.app (.var 1) (.var 0))

private theorem seed {x d b a : CoreComp n K} :
    CoreTyping (ctx x d b) (.var 0) a ↔ Below x a := by
  refine (Typing.var_iff (Model n K) (rowView n K) (signatures n K) (ctx x d b) 0 a).trans ?_
  simp [ctx, BindingLookup, Below]
  exact RecursiveEffects.BindingTyping.mono_iff _ _ _ _ _

theorem typing (x d b r : CoreComp n K) :
    CoreTyping (ctx x d b) body r ↔ Below x d ∧ Below b d ∧ Below b r := by
  constructor
  · intro h
    obtain ⟨⟨i, inner, id⟩, br⟩ := app.mp h
    obtain ⟨⟨a, ha, ad⟩, bi⟩ := app.mp inner
    exact ⟨chain (seed.mp ha) ad, chain bi id, br⟩
  · rintro ⟨xd, bd, br⟩
    have inner : CoreTyping (ctx x d b) (.app (.var 1) (.var 0)) b :=
      app.mpr ⟨⟨x, seed.mpr (refl x), xd⟩, refl b⟩
    exact app.mpr ⟨⟨b, inner, bd⟩, br⟩

inductive Port where | seed | domain | result

def callback : CompTerm Port :=
  .pure (.arrow (.var .domain) (.var .domain) (.var .result) (.var .result))

def scheme (e : Expr K K (Fin n)) : Scheme K (Fin n) Port :=
  principal (OperationalCorrespondence.signatureTerms K Port)
    [.mono (.var .seed), .mono callback] e

def assignment (x d b : CoreComp n K) : Port → CoreComp n K
  | .seed => x
  | .domain => d
  | .result => b

def permits (e : Expr K K (Fin n)) (x d b r : CoreComp n K) : Prop :=
  (scheme e).Holds (Model n K) (rowView n K) (extend (assignment x d b) r)

private theorem permits_iff (e : Expr K K (Fin n)) (x d b r : CoreComp n K) :
    permits e x d b r ↔ CoreTyping (ctx x d b) e r := by
  have empty : EnvRel (Model n K) (rowView n K) (signatures n K) (assignment x d b) [] [] := by
    intro i c
    simp [RecursiveEffects.SchemeLookup, BindingLookup]
  exact principal_exact (Model n K) (rowView n K) (signatures n K) e
    (OperationalCorrespondence.signatureTerms K Port) _ (ctx x d b) (assignment x d b)
    ((empty.mono callback).mono (.var .seed)) (fun _ => rfl) r

abbrev admits (x d b r : CoreComp n K) := permits body x d b r

/-- Eliminate every auxiliary slot from the actual generated formula. -/
theorem exact_constraints (x d b r : CoreComp n K) :
    admits x d b r ↔ Below x d ∧ Below b d ∧ Below b r :=
  (permits_iff body x d b r).trans (typing x d b r)

/-- k counts the extra applications after the first two. -/
def repeatBody : Nat → Expr K K (Fin n)
  | 0 => body
  | k+1 => .app (.var 1) (repeatBody k)

theorem repeated (k : Nat) (x d b r : CoreComp n K) :
    permits (repeatBody k) x d b r ↔ Below x d ∧ Below b d ∧ Below b r := by
  rw [permits_iff]
  induction k generalizing r with
  | zero => exact typing x d b r
  | succ k ih =>
    rw [repeatBody, app]
    constructor
    · rintro ⟨⟨i, hi, _⟩, br⟩
      obtain ⟨xd, bd, _⟩ := (ih i).mp hi
      exact ⟨xd, bd, br⟩
    · rintro ⟨xd, bd, br⟩
      exact ⟨⟨b, (ih b).mpr ⟨xd, bd, refl b⟩, bd⟩, br⟩

/-- A pure Boolean guard may bypass every application and return the seed. -/
theorem optional (k : Nat) (x d b r : CoreComp n K) (g : Expr K K (Fin n))
    (guard : CoreTyping (ctx x d b) g (.base .bool, emptyRow)) :
    permits (.branch g (repeatBody k) (.var 0)) x d b r ↔
      permits (repeatBody k) x d b r ∧ Below x r := by
  rw [permits_iff, repeated]
  refine (Typing.branch_iff (Model n K) (rowView n K) (signatures n K) (ctx x d b)
    g (repeatBody k) (.var 0) r).trans ?_
  have arm (t : CoreComp n K) := (permits_iff (repeatBody k) x d b t).symm.trans
    (repeated k x d b t)
  constructor
  · rintro ⟨_, y, z, _, yes, no, upper⟩
    obtain ⟨xd, bd, by'⟩ := (arm y).mp yes
    have yr : Below y r :=
      ⟨.trans (.unionLeft _ _) upper.1, fun o h => upper.2 o (.inr (.inl h))⟩
    have zr : Below z r :=
      ⟨.trans (.unionRight _ _) upper.1, fun o h => upper.2 o (.inr (.inr h))⟩
    exact ⟨⟨xd, bd, chain by' yr⟩, chain (seed.mp no) zr⟩
  · rintro ⟨all, xr⟩
    refine ⟨emptyRow, r, x, guard, (arm r).mpr all, seed.mpr (refl _),
      .unionElim (.refl _) xr.1, ?_⟩
    rintro o (h | h | h)
    · exact False.elim h
    · exact h
    · exact xr.2 o h

/- Pure comparison: allow subtyping even when the intermediate input and
   output are tied to one type T. This is not a formalization of Koka. -/
abbrev Le (x y : CoreType n K) := StructuralBase.Subtype Included x y
abbrev val (x : CoreType n K) : CoreComp n K := (x, emptyRow)
def shared (x d b r : CoreType n K) : Prop :=
  ∃ t, Le x t ∧ Le t d ∧ Le b t ∧ Le t r

theorem shared_iff (x d b r : CoreType n K) :
    shared x d b r ↔ admits (val x) (val d) (val b) (val r) ∧ Le x r := by
  rw [exact_constraints]
  constructor
  · rintro ⟨t, xt, td, bt, tr⟩
    exact ⟨⟨⟨.trans xt td, fun _ h => h⟩, ⟨.trans bt td, fun _ h => h⟩,
      ⟨.trans bt tr, fun _ h => h⟩⟩, .trans xt tr⟩
  · rintro ⟨⟨xd, bd, br⟩, xr⟩
    exact ⟨.union x b, .unionLeft _ _, .unionElim xd.1 bd.1, .unionRight _ _,
      .unionElim xr br.1⟩

theorem separation :
    let s : CoreType 1 Unit := .base .str
    let i : CoreType 1 Unit := .base .int
    admits (val s) (val .top) (val i) (val i) ∧ ¬ shared s .top i i ∧
    ¬ admits (val s) (val s) (val i) (val i) := by
  dsimp only
  refine ⟨(exact_constraints ..).mpr ?_, ?_, ?_⟩
  · exact ⟨⟨.top _, fun _ h => h⟩, ⟨.top _, fun _ h => h⟩, refl _⟩
  · exact fun h => StructuralBase.str_not_int ((shared_iff ..).mp h).2
  · exact fun h => StructuralBase.int_not_str ((exact_constraints ..).mp h).2.1.1

#print axioms typing
#print axioms exact_constraints
#print axioms shared_iff
#print axioms separation
#print axioms repeated
#print axioms optional

end Twice

-- The independent results quoted in the companion text.
#print axioms Yulang.StructuralBase.union_is_join
#print axioms Yulang.RecursiveEffects.principal_exact
#print axioms Yulang.RecursiveEffects.principal_most_general
#print axioms Yulang.RecursiveRows.least_principal
#print axioms Yulang.RecursiveRows.derives_iff_forced
#print axioms Yulang.RecursiveRows.upper_constraints_exact
#print axioms Yulang.RecursiveRows.Examples.growing_has_no_finite_model
#print axioms Yulang.RecursiveRowGraph.reachable_iff_derives
#print axioms Yulang.RowTransportNormalForm.execution_normal_form
#print axioms Yulang.RowTransportNormalForm.Examples.roundtrip_rejects_debt
#print axioms Yulang.CyclicRows.SeededCycle.solve_exact
#print axioms Yulang.CyclicRows.SeededCycle.check_exact
#print axioms Yulang.CyclicRows.SeededCycle.solution_least
#print axioms Fresh.Effect.Parameter.state_interval
#print axioms Fresh.Effect.Parameter.endpoints_exact
#print axioms Fresh.Interval.LetPoly.principal
#print axioms Fresh.Interval.LetPoly.rejection
#print axioms Fresh.Interval.LetPoly.query_exact
#print axioms Yulang.UnifiedInference.Certified.verified
