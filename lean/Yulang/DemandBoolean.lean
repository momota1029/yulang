import Yulang.DemandSpineMethod

/-!
# Signed Boolean formulas as type demands on a fixed closed expression

The expression is always the identity. A literal demands an arrow between
two tuples. Its coordinate is fixed at int for true or str for false.
All other coordinates have a bottom input and a top output. One arrow
witness must satisfy every chosen leaf, so its domain cannot accommodate
both polarities of one coordinate. Neither effects nor operations are
needed. Unions and intersections preserve the formula's branching.
-/

namespace Yulang.Demand.Boolean

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (nodes checkSigned checkSigned_exact)

abbrev M := model 0 Nat
abbrev V := rowView 0 Nat
abbrev C := Comp M
abbrev T := Ty 0 Nat
abbrev Literal (n : Nat) := Fin n × Bool

def sig : Empty → Signature M Nat := Empty.elim
def identity : Expr Empty Nat (Fin 0) := .lam (.var 0)

variable {n : Nat}

private def tuple : (n : Nat) → (Fin n → T) → T
  | 0, _ => .base .int
  | k + 1, f => .pair (f 0) (tuple k fun i => f i.succ)

private theorem tuple_iff (x y : Fin n → T) :
    Subtype (tuple n x) (tuple n y) ↔ ∀ i, Subtype (x i) (y i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => .refl _⟩
  | succ k ih =>
    rw [tuple, tuple, pairOptions_spec, pairOptions]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨head, tail⟩
      exact Fin.cases head ((ih _ _).mp tail)
    · intro h
      exact ⟨h 0, (ih _ _).mpr (fun i => h i.succ)⟩

private def bit (b : Bool) : T := if b then .base .int else .base .str

private def lower (l : Literal n) : T :=
  tuple n fun i => if i = l.1 then bit l.2 else .bottom

private def upper (l : Literal n) : T :=
  tuple n fun i => if i = l.1 then bit l.2 else .top

def target : Circuit (Literal n) → T
  | .yes => .top
  | .no => .bottom
  | .atom l => .arrow (lower l) [] (upper l) []
  | .both p q => .inter (target p) (target q)
  | .either p q => .union (target p) (target q)

def Satisfiable (q : Circuit (Literal n)) : Prop :=
  ∃ f : Fin n → Bool, q.Holds (fun l => f l.1 = l.2)

private def fits (a b : C) (l : Literal n) :=
  Comp.le M (lower l, []) a ∧ Comp.le M b (upper l, [])

/-- For a fixed witness, all Boolean connectives act on the same two bounds. -/
private theorem encode_iff (a b : C) (q : Circuit (Literal n)) :
    Subtype (Comp.arrow M a b) (target q) ↔ q.Holds (fits a b) := by
  rw [← arrowCircuit_iff]
  induction q <;> simp only [target, arrowCircuit, Circuit.Holds, fits, *]

private def tupleOf (f : Fin n → Bool) : C := (tuple n (fun i => bit (f i)), [])

private theorem encode_bit (f : Fin n → Bool) (l : Literal n) (sat : f l.1 = l.2) :
    fits (tupleOf f) (tupleOf f) l := by
  refine ⟨⟨?_, row_refl _⟩, ?_, row_refl _⟩
  · apply (tuple_iff _ _).mpr
    intro i
    split
    · rename_i eq
      rw [eq, sat]
      exact .refl _
    · exact .bottom _
  · apply (tuple_iff _ _).mpr
    intro i
    split
    · rename_i eq
      rw [eq, sat]
      exact .refl _
    · exact .top _

/-- Test the positive lower bound against the whole domain. Even a
non-tuple domain admitted by the typing rule can be decoded this way. -/
def decode (a : C) (i : Fin n) : Bool := checkSigned (lower (i, true)) a.1

private theorem decode_bit (a b : C) (ab : Comp.le M a b)
    (l : Literal n) (ok : fits a b l) : decode a l.1 = l.2 := by
  rcases l with ⟨i, _ | _⟩
  · apply Bool.eq_false_iff.mpr
    intro positive
    have pos := (checkSigned_exact _ _).mp positive
    have clash : Subtype (lower (i, true)) (upper (i, false)) :=
      .trans pos (.trans ab.1 ok.2.1)
    have impossible := (tuple_iff _ _).mp clash i
    simp only [ite_true] at impossible
    exact int_not_str impossible
  · exact (checkSigned_exact _ _).mpr ok.1.1

/-- The closed identity has the requested computation type precisely for
satisfiable formulas, for any number of variables, including zero. -/
theorem typing_iff (q : Circuit (Literal n)) :
    Typing M V sig [] identity (target q, []) ↔ Satisfiable q := by
  rw [identity, Typing.lam_iff]
  constructor
  · rintro ⟨a, b, body, sub⟩
    have ab : Comp.le M a b := by
      simpa [BindingLookup] using body
    exact ⟨decode a, q.Holds_mono (decode_bit a b ab) ((encode_iff a b q).mp sub.1)⟩
  · rintro ⟨f, ok⟩
    refine ⟨tupleOf f, tupleOf f, .var rfl (.mono ⟨.refl _, row_refl _⟩), ?_, row_refl _⟩
    exact (encode_iff _ _ q).mpr (q.Holds_mono (encode_bit f) ok)

private theorem tuple_size (f : Fin n → T) (one : ∀ i, nodes (f i) = 1) :
    nodes (tuple n f) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuple, nodes, one, ih _ (fun i => one i.succ)]
    omega

/-- Exact tree size. Each literal is replaced by one arrow and two
tuples of size 2n+1. Each connective contributes one type node. -/
theorem target_size (q : Circuit (Literal n)) :
    nodes (target q) = q.nodeCount + (4 * n + 2) * q.atomCount := by
  induction q with
  | yes | no => simp [target, nodes, Circuit.nodeCount, Circuit.atomCount]
  | atom l =>
    have scalar : nodes (bit l.2) = 1 := by unfold bit; split <;> rfl
    have lo : nodes (lower l) = 2 * n + 1 := by
      apply tuple_size
      intro i
      split
      · exact scalar
      · rfl
    have hi : nodes (upper l) = 2 * n + 1 := by
      apply tuple_size
      intro i
      split
      · exact scalar
      · rfl
    rw [target, nodes, lo, hi, Circuit.nodeCount, Circuit.atomCount]
    omega
  | both p q left right | either p q left right =>
    rw [target, nodes, left, right, Circuit.nodeCount, Circuit.atomCount, Nat.mul_add]
    omega

/-- The ordinary open compiler also preserves the reduction. -/
theorem compiled_iff (mode : Policy) (q : Circuit (Literal n)) :
    Plan.Holds emptyEnv (compile sig mode identity [] (target q, [])) ↔ Satisfiable q :=
  (closed_iff ..).trans (typing_iff q)

/-! ## The symbolic translation reaches the same family

A path that accepts with no atom would bypass the symbolic projection.
For a nonempty variable set one tautological clause rules out that path
without changing satisfiability. All remaining choices stay in the circuit.
-/

private def body := Symbolic.leaf sig .full [] (.var 0)

private def project (p : C × C) : Circuit (Bound Unit C) :=
  .both (.atom (.lo () p.1)) (.atom (.hi () p.2))

private theorem expand (p : Circuit (C × C)) :
    p.expand body 0 = some (p.subst project, 0) := by
  induction p with
  | yes | no | atom => rfl
  | both p q hp hq | either p q hp hq =>
    rw [Circuit.expand, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq, Circuit.subst]
    rfl

private theorem projection_size (q : Circuit (Literal n)) :
    ((arrowCircuit (target q)).subst project).nodeCount = q.nodeCount + 2 * q.atomCount := by
  induction q with
  | yes | no | atom => rfl
  | both p q hp hq | either p q hp hq =>
    rw [target, arrowCircuit, Circuit.subst, Circuit.nodeCount, hp, hq,
      Circuit.nodeCount, Circuit.atomCount]
    omega

def withClause (i : Fin n) (q : Circuit (Literal n)) : Circuit (Literal n) :=
  .both (.either (.atom (i, true)) (.atom (i, false))) q

theorem withClause_iff (i : Fin n) (q : Circuit (Literal n)) :
    Satisfiable (withClause i q) ↔ Satisfiable q := by
  apply exists_congr
  intro f
  change (f i = true ∨ f i = false) ∧ _ ↔ _
  exact and_iff_right (by cases f i <;> simp)

/-- The actual symbolic projection succeeds with zero fork budget.
Solving that single shared input is equivalent to the given formula. -/
theorem symbolic_iff (i : Fin n) (q : Circuit (Literal n)) :
    ∃ p : Circuit (Bound Unit C),
      Symbolic.constraints sig .full [] (.var 0)
        (.require 0 (target (withClause i q), [])) 0 = some (p, 0) ∧
      p.nodeCount = q.nodeCount + 2 * q.atomCount + 8 ∧
      (p.solve (.isolated Unit) = true ↔ Satisfiable q) := by
  let t := target (withClause i q)
  let p := (arrowCircuit t).subst project
  have hit : Symbolic.constraints sig .full [] (.var 0)
      (.require 0 (t, [])) 0 = some (p, 0) := by
    change Symbolic.project sig .full [] (.var 0) (arrowCircuit t) 0 = _
    have active : (arrowCircuit t).eval (fun _ => false) = false := rfl
    rw [Symbolic.project, active]
    exact expand _
  have empty : Matches ([] : Locals C) ([] : List (Binding M Empty Nat (Fin 0))) :=
    fun _ _ h => by simp at h
  have size : p.nodeCount = q.nodeCount + 2 * q.atomCount + 8 := by
    rw [show p.nodeCount = _ from projection_size (withClause i q)]
    simp only [withClause, Circuit.nodeCount, Circuit.atomCount]
    omega
  refine ⟨p, hit, size, ?_⟩
  rw [Symbolic.solve_iff, Symbolic.constraints_iff empty hit, ← withClause_iff i q,
    ← typing_iff, Shared]
  constructor
  · rintro ⟨a, ha, uses⟩
    have le : Comp.le M a (t, []) := by
      simpa [BindingLookup] using uses
    exact widen ha le
  · intro h
    refine ⟨(t, []), h, ?_⟩
    have self : Comp.le M (t, []) (t, []) := ⟨.refl _, row_refl _⟩
    simpa [BindingLookup] using self

/-- This family reaches the component method itself, without a
fallback to ordinary arrow enumeration. -/
theorem method_iff (i : Fin n) (q : Circuit (Literal n)) :
    (Spine.method sig .full ⟨0, none⟩).tryShared identity []
      (.require 0 (target (withClause i q), [])) = some true ↔ Satisfiable q := by
  obtain ⟨p, hit, _, spec⟩ := symbolic_iff i q
  change Spine.tryBody sig .full ⟨0, none⟩ (.var 0) []
    (.require 0 (target (withClause i q), [])) = some true ↔ _
  simp only [Spine.tryBody, hit, Option.bind_eq_bind, Option.bind_some,
    Spine.one_unlimited, Option.some.injEq, spec]

end Yulang.Demand.Boolean
