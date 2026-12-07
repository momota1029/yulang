import Yulang.I143CapturedBatch689

/-! A faithful finite menu contains basic tags, pairs of bases and
pure arrows between bases. Distinct root heads are observed by an
actual head query; component types are separated by base observations.
Thus explicit grounding can be extended without conflating the family
declaration with the structural type of one of its instances. -/
namespace Yulang.I143.C689.StructuredKeys
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Subtype Equivalent rowEmpty)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open C685.ArrowShape (E)
open ProducerContextual (Head)
open Core.PresenceGeneration (TyTerm)
open Yulang.Inference (Base)
open FiniteGroundFamilies (digit digit_lt digit_inj)

inductive Shape where
  | atom : Base → Shape
  | pair : Base → Base → Shape
  | arrow : Base → Base → Shape
  deriving DecidableEq

def Shape.ty : Shape → Ty
  | .atom a => .base a
  | .pair a b => Common.pair (.base a) (.base b)
  | .arrow a b => Common.arrow (.base a) rowEmpty (.base b) rowEmpty

def Shape.term : Shape → TyTerm Empty
  | .atom a => .base a
  | .pair a b => .pair (.base a) (.base b)
  | .arrow a b => .arrow (.base a) .empty (.base b) .empty

theorem eval_term (a : Shape) : a.term.eval Common.model Empty.elim = a.ty := by
  cases a <;> rfl

def Shape.head : Shape → Head
  | .atom a => .base a
  | .pair _ _ => .pair
  | .arrow _ _ => .arrow

def headProbe (h : Head) : E := ⟨fun _ => .top,fun _ => [h]⟩

theorem head_probe (a : Shape) (h : Head) :
    ProbeAt Common.rowLe 0 (headProbe h) (Common.observeTy 0 a.ty) (.role 0) ↔ a.head = h := by
  rw [C685.HeadDecision.role]
  cases a with
  | atom b =>
    change decide (Head.base b ∈ [h]) = true ↔ Head.base b = h
    simp
  | pair a b =>
    change decide (Head.pair ∈ [h]) = true ↔ Head.pair = h
    simp
  | arrow a b =>
    change decide (Head.arrow ∈ [h]) = true ↔ Head.arrow = h
    simp

theorem head_of_le (a b : Shape) (le : Subtype a.ty b.ty) : a.head = b.head := by
  let h := b.head
  have probe := (head_probe b h).mpr rfl
  exact (head_probe a h).mp ((producerLeAt_iff_probe _ _ _).mp (le 0 0) _ _ probe)

theorem equivalent_iff (a b : Shape) : Equivalent a.ty b.ty ↔ a = b := by
  constructor
  · intro eq
    have hd := head_of_le a b eq.1
    cases a with
    | atom x =>
      cases b with
      | atom y => exact congrArg Shape.atom ((FiniteGroundFamilies.base_equivalent x y).mp eq)
      | pair y z => cases hd
      | arrow y z => cases hd
    | pair x y =>
      cases b with
      | atom z => cases hd
      | arrow z w => cases hd
      | pair z w =>
        have f := (Common.common_pair_iff _ _ _ _).mp eq.1
        have r := (Common.common_pair_iff _ _ _ _).mp eq.2
        have aEq := (BaseOrder.base_iff x z).mp f.1
        have bEq := (BaseOrder.base_iff y w).mp f.2
        simp [aEq,bEq]
    | arrow x y =>
      cases b with
      | atom z => cases hd
      | pair z w => cases hd
      | arrow z w =>
        have f := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp eq.1
        have aEq := (BaseOrder.base_iff z x).mp f.1
        have bEq := (BaseOrder.base_iff y w).mp f.2.2.1
        simp [← aEq,bEq]
  · rintro rfl
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def Shape.number : Shape → Nat
  | .atom a => digit a
  | .pair a b => 4 + 4*digit a + digit b
  | .arrow a b => 20 + 4*digit a + digit b

theorem number_lt (s : Shape) : s.number < 36 := by
  cases s with
  | atom a => simp only [Shape.number]; have h := digit_lt a; omega
  | pair a b | arrow a b => simp only [Shape.number]; have h := digit_lt a; have i := digit_lt b; omega

private theorem pair_digits {a b c d : Base} (h : 4*digit a + digit b = 4*digit c + digit d) :
    a = c ∧ b = d := by
  have hb := digit_lt b
  have hd := digit_lt d
  have left : digit a = digit c := by omega
  have right : digit b = digit d := by omega
  exact ⟨digit_inj left,digit_inj right⟩

theorem number_inj (a b : Shape) (h : a.number = b.number) : a = b := by
  cases a <;> cases b <;> simp only [Shape.number] at h
  case atom.atom a b => rw [digit_inj h]
  case pair.pair a b c d =>
    have q : 4*digit a + digit b = 4*digit c + digit d := by omega
    obtain ⟨rfl,rfl⟩ := pair_digits q
    rfl
  case arrow.arrow a b c d =>
    have q : 4*digit a + digit b = 4*digit c + digit d := by omega
    obtain ⟨rfl,rfl⟩ := pair_digits q
    rfl
  all_goals
    rename_i a b
    have ha := digit_lt a
    have hb := digit_lt b
    try omega
    all_goals
      rename_i c
      have hc := digit_lt c
      try omega
      all_goals
        rename_i d
        have hd := digit_lt d
        omega

structure Class where
  declaration : Nat
  arg : Shape
  deriving DecidableEq

def Class.key (x : Class) : Nat := 36*x.declaration+x.arg.number

theorem keys_inj (x y : Class) (same : x.key = y.key) : x = y := by
  have hx := number_lt x.arg
  have hy := number_lt y.arg
  unfold Class.key at same
  have decl : x.declaration = y.declaration := by omega
  have arg : x.arg.number = y.arg.number := by omega
  have e := number_inj x.arg y.arg arg
  cases x; cases y
  congr

def specialise (v : Fin n → Shape) (r : SymbolicCenter.Ref n) : Class :=
  ⟨r.declaration,v r.center⟩

theorem faithful (v : Fin n → Shape) (x y : SymbolicCenter.Ref n) :
    (specialise v x).key = (specialise v y).key ↔
      SymbolicCenter.GroundMatch (fun k => (v k).ty) x y := by
  constructor
  · intro h
    have same := keys_inj _ _ h
    exact ⟨congrArg Class.declaration same,(equivalent_iff _ _).mpr (congrArg Class.arg same)⟩
  · rintro ⟨decl,body⟩
    have same : v x.center = v y.center := (equivalent_iff _ _).mp body
    simp [specialise,decl,same]

end Yulang.I143.C689.StructuredKeys
