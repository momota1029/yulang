import Yulang.StructuralReference
import Std.Data.TreeSet

/-!
# Mandatory decompositions in signed structural comparisons

Once a producer is a union, both members have to pass. Failure of
either is final. The dual statement applies to an intersection on
the demand side. Reverse the direction at every arrow input.
Only an intersection on the left or a union on the right can require
the more general rule search. Neither occurs in a polar comparison.

Parameterizing the observation lets the executable and its cost
model use the same short circuits. The normal instance returns Bool.
-/
namespace Yulang.StructuralDecisions.Focus

open SignedStructural
variable {d : Nat} {K : Type u} {α : Type}
local notation "T" => Ty d K

structure Ops (α : Type) where
  leaf : Bool → α
  search : Bool → α
  both : α → (Unit → α) → α
  visit : (Unit → α) → α

def Ops.observe (o : Ops α) (x : α) : α := o.visit (fun _ => x)

def plain : Ops Bool where
  leaf := id
  search := id
  both x y := x && y ()
  visit k := k ()

structure Count where
  answer : Bool
  calls : Nat
  searches : Nat

def counted : Ops Count where
  leaf b := ⟨b, 0, 0⟩
  search b := ⟨b, 0, 1⟩
  both x y :=
    if x.answer then
      let z := y ()
      ⟨z.answer, x.calls + z.calls, x.searches + z.searches⟩
    else x
  visit k :=
    let x := k ()
    {x with calls := x.calls + 1}

def every (o : Ops α) (f : Nat → α) : List Nat → α
  | [] => o.leaf true
  | i :: is => o.both (f i) (fun _ => every o f is)

/-- Deduplicate on the way to the next test. A missing first field
does not require building an index of the rest of the target. -/
def visible (o : Ops α) (f : Nat → α) (seen : Std.TreeSet Nat) : List Nat → α
  | [] => o.leaf true
  | i :: is =>
    if i ∈ seen then visible o f seen is
    else o.both (f i) (fun _ => visible o f (seen.insert i) is)

private theorem visible_aux (o : Ops α) (f : Nat → α) (seen : Std.TreeSet Nat) (ls : List Nat) :
    visible o f seen ls = every o f (ls.filter (fun i => decide (i ∉ seen))).eraseDups := by
  induction ls generalizing seen with
  | nil => rfl
  | cons i is ih =>
    rw [visible, List.filter_cons]
    by_cases h : i ∈ seen
    · simp [h, ih]
    · have same : (fun j => decide (j ∉ seen.insert i)) =
          (fun j => (!(j == i)) && decide (j ∉ seen)) := by
        funext j
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq,
          not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
        rw [eq_comm (a := i)]
      simp only [h, not_false_eq_true, decide_true, ite_false, ite_true, List.eraseDups_cons,
        every, List.filter_filter]
      rw [ih, same]

theorem visible_empty (o : Ops α) (f : Nat → α) (ls : List Nat) :
    visible o f ∅ ls = every o f ls.eraseDups := by
  rw [visible_aux, List.filter_eq_self.mpr]
  simp

def mixed : T → T → Bool
  | .inter .., _ | _, .union .. => true
  | _, _ => false

variable [DecidableEq K]

def rowCheck (r s : Directed.Row d K) : Bool :=
  decide (r = s) || signedRowCheck r s

theorem rowCheck_exact (r s : Directed.Row d K) : rowCheck r s = true ↔ RowLe r s := by
  simp only [rowCheck, Bool.or_eq_true, decide_eq_true_eq, signedRowCheck_exact]
  exact or_iff_right_of_imp fun eq => eq ▸ fun _ mem => mem

def scan (o : Ops α) (a b : T) : α :=
  -- Reflexivity must precede both splits, including below constructors.
  -- Otherwise an equal mixed type can expose an exponential search.
  o.visit fun _ => if a = b then o.leaf true else match a, b with
  | .bottom, _ | _, .top => o.leaf true
  | .union x y, t => o.both (scan o x t) (fun _ => scan o y t)
  | t, .inter x y => o.both (scan o t x) (fun _ => scan o t y)
  | .pair x y, .pair z w => o.both (scan o x z) (fun _ => scan o y w)
  | .variant i x, .variant j y => if i = j then scan o x y else o.leaf false
  | .arrow x r y s, .arrow z u w v =>
    o.both (scan o z x) fun _ =>
      if rowCheck u r then
        o.both (scan o y w) (fun _ => o.leaf (rowCheck s v))
      else o.leaf false
  | source, target =>
    if isRecord source && isRecord target then
      visible o (fun label =>
        match field source label, field target label with
        | some actual, some expected => scan o actual.val expected.val
        | _, _ => o.leaf false) ∅ (labels target)
    else if mixed source target then o.search (check signedRowCheck source target)
    else o.leaf false
termination_by nodes a + nodes b
decreasing_by
  all_goals try simp_wf
  all_goals try simp only [nodes]
  all_goals first
    | omega
    | have hs := actual.property
      have ht := expected.property
      omega

end Yulang.StructuralDecisions.Focus
