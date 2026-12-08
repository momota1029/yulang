import Yulang.I146RecordEscapePublicC702

/-! Uniform finite use trees of one saved symbolic record closure.
Freshening follows the actual visitor's count and pairing order.
Each escaping value can independently instantiate the same saved
declaration; immediate/latent effects still have their ordinary rules. -/
namespace Yulang.I146.C702.Records.Policy.Trees

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C702.Records.Open (recordAst)
open Yulang.I146.C702.Records.UseModel (Tree Args model)
open Yulang.I144.C690.FamilySemantics (productComp)
open Common (rowEmpty)

variable {n : Nat} {table : Table n}

def ast : Tree → Resolved 1
  | .value => .var 0
  | .call b => .app (.var 0) (.lit b)
  | .pair l r => .pair (ast l) (ast r)

theorem source_tree_identically_interprets_the_ordinary_use_tree (t : Tree) :
    (ast t).embed = t.ast := by
  induction t with
  | value | call _ => rfl
  | pair l r L R => simp only [ast,Resolved.embed,Tree.ast,L,R]

def count : Tree → Nat
  | .value | .call _ => 1
  | .pair l r => count l + count r

theorem count_has_a_leaf (t : Tree) : 0 < count t := by
  induction t with
  | value | call _ => exact Nat.succ_pos 0
  | pair l r L R => simp only [count]; omega

def actual (first second : Nat) (f : Expr table) (j : Nat) : Tree → Step n
  | .value => useSaved first second f j
  | .call b => usedResult first second f j b
  | .pair l r => (actual first second f j l).combine .pair (actual first second f (j+count l) r)

def initial (first second : Nat) (f : Expr table) (t : Tree) : Resolved 1 :=
  .letE (rhs first second f) (ast t)

theorem actual_use_tree_restores_each_local_at_its_own_slot (first second : Nat)
    (f : Expr table) (j : Nat) (t : Tree) :
    visitWith afterWidth table [.poly (stored first second f) 0 1] (ast t) j =
      some (actual first second f j t,j+count t) := by
  induction t generalizing j with
  | value => rfl
  | call b => exact single_call_uses_its_actual_saved_frame first second f b j
  | pair l r L R =>
    rw [ast,visitWith]
    simp only [bind,L,Option.bind_some,R,Option.pure_def,actual,count,Nat.add_assoc]

theorem actual_use_tree_leaves_no_unsolved_obligations (first second : Nat) (f : Expr table) (j : Nat)
    (t : Tree) : (actual first second f j t).needs = [] := by
  induction t generalizing j with
  | value | call _ => rfl
  | pair l r L R =>
    change (actual first second f j l).needs ++ (actual first second f (j+count l) r).needs = []
    rw [L,R]
    rfl

theorem actual_let_uses_exactly_one_saved_family_and_its_local_intervals
    (first second : Nat) (f : Expr table) (t : Tree) :
    visitWith afterWidth table [] (initial first second f t) 0 =
      some (actual first second f 1 t,1+count t) := by
  rw [initial,visitWith]
  simp only [bind,open_record_rhs_is_actually_saved,Option.bind_some]
  change (do
    let (code,cut) ← visitWith afterWidth table [.poly (stored first second f) 0 1] (ast t) 1
    return ({code with needs := code.needs},cut)) = _
  rw [actual_use_tree_restores_each_local_at_its_own_slot]
  rfl

def actualArguments (q : Nat → Computation) (j : Nat) : (t : Tree) → Args t
  | .value => .value (q j)
  | .call b => .call b
  | .pair l r => .pair (actualArguments q j l) (actualArguments q (j+count l) r)

theorem interpreted_tree_is_the_independent_model_for_its_arguments
    (first second : Nat) (f : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation)
    (j : Nat) (t : Tree) :
    (actual first second f j t).code.eval Common.model (decode v q) =
      model (makeRecord first second (f.model v)) (actualArguments q j t) := by
  induction t generalizing j with
  | value => exact escape_uses_the_fresh_formal_and_the_same_centers first second f v q j
  | call b => exact each_fresh_application_reads_the_same_captured_field first second f v q j b
  | pair l r L R =>
    have joinModel (a b : Step n) :
        (a.combine .pair b).code.eval Common.model (decode v q) =
          productComp (a.code.eval Common.model (decode v q)) (b.code.eval Common.model (decode v q)) :=
      Prod.ext rfl (eval_join _ _ _)
    rw [actual,joinModel,L,R]
    rfl

theorem actual_arguments_only_read_the_tree_interval
    (t : Tree) (q p : Nat → Computation) (j : Nat)
    (agreement : ∀ i, j ≤ i → i < j+count t → q i = p i) :
    actualArguments q j t = actualArguments p j t := by
  induction t generalizing j with
  | value =>
    have same := agreement j (Nat.le_refl _) (Nat.lt_succ_self _)
    exact congrArg Args.value same
  | call _ => rfl
  | pair l r L R =>
    have h1 := L j (fun i lb ub => agreement i lb (by simp only [count]; omega))
    have h2 := R (j+count l) (fun i lb ub => agreement i (by omega) (by simp only [count]; omega))
    change Args.pair (actualArguments q j l) (actualArguments q (j+count l) r) = _
    rw [h1,h2]
    rfl

theorem every_independent_tree_instantiation_is_represented
    {t : Tree} (args : Args t) (j : Nat) :
    ∃ q : Nat → Computation, actualArguments q j t = args := by
  induction args generalizing j with
  | value a => exact ⟨fun _ => a,rfl⟩
  | call b => exact ⟨fun _ => (.bottom,rowEmpty),rfl⟩
  | @pair l r L R ihL ihR =>
    obtain ⟨p,hp⟩ := ihL j
    obtain ⟨q,hq⟩ := ihR (j+count l)
    let f : Nat → Computation := fun i => if i < j+count l then p i else q i
    have left := actual_arguments_only_read_the_tree_interval l f p j
      (fun _ _ ub => ite_eq_left ub)
    have right := actual_arguments_only_read_the_tree_interval r f q (j+count l)
      (fun _ lb _ => ite_eq_right (Nat.not_lt.mpr lb))
    refine ⟨f,?_⟩
    rw [actualArguments,left,right,hp,hq]

theorem actual_family_let_use_tree_is_exact_over_all_named_assignments (first second : Nat)
    (f : Expr table) (v : Fin n → Common.Ty) (t : Tree) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,initial first second f t⟩) v out ↔
      ∃ q : Nat → Computation, Comp.le Common.model
        ((actual first second f 1 t).code.eval Common.model (decode v q)) out := by
  change Typing (Yulang.I143.C689.SymbolicTyping.semantics table v) []
    (.letE (.lam (recordAst (bindingFields first second f)).embed) (ast t).embed) out ↔ _
  rw [source_tree_identically_interprets_the_ordinary_use_tree]
  refine (UseModel.any_ordinary_let_use_tree_has_the_exact_independent_models _ [] _ (make_record_mono _ _ _)
    _ (every_typing_of_the_bound_record_lambda_has_a_formal_model first second f v) t out).trans ?_
  constructor
  · rintro ⟨args,ok⟩
    obtain ⟨q,read⟩ := every_independent_tree_instantiation_is_represented args 1
    exact ⟨q,by rw [interpreted_tree_is_the_independent_model_for_its_arguments,read]; exact ok⟩
  · rintro ⟨q,ok⟩
    rw [interpreted_tree_is_the_independent_model_for_its_arguments] at ok
    exact ⟨actualArguments q 1 t,ok⟩

end Yulang.I146.C702.Records.Policy.Trees
