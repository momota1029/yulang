import Yulang.GeneralDeclarativeI65I74G21UnionFiniteValuations541

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence Row rowLe rowEmpty rowJoin)
abbrev Bits := Nat → Bool
abbrev Rows := Nat → Row

inductive Term where
  | empty
  | free (n : Nat)
  | fixed (n : Nat)
  | join (a b : Term)

def Term.rows (free fixed : Rows) : Term → Row
  | .empty => rowEmpty
  | .free n => free n
  | .fixed n => fixed n
  | .join a b => rowJoin (a.rows free fixed) (b.rows free fixed)

def Term.bits (free fixed : Bits) : Term → Bool
  | .empty => false
  | .free n => free n
  | .fixed n => fixed n
  | .join a b => a.bits free fixed || b.bits free fixed

def Term.names : Term → List Nat
  | .empty | .fixed _ => []
  | .free n => [n]
  | .join a b => a.names ++ b.names

def Matches (rows : Rows) (atOcc : Occurrence) (pattern : Bits) : Prop :=
  ∀ n, pattern n = true ↔ rows n atOcc

structure ExactProfiles (fixed : Rows) (patterns : List Bits) : Prop where
  covers : ∀ occurrence, ∃ p ∈ patterns, Matches fixed occurrence p
  realized : ∀ p ∈ patterns, ∃ occurrence, Matches fixed occurrence p

theorem term_point_semantics {fixed free : Rows} {o : Occurrence} {x y : Bits}
    (ff : Matches free o x) (fc : Matches fixed o y) (t : Term) :
    t.bits x y = true ↔ t.rows free fixed o := by
  induction t with
  | empty => simp [Term.bits,Term.rows,rowEmpty]
  | free n => exact ff n
  | fixed n => exact fc n
  | join l r hl hr => simp [Term.bits,Term.rows,rowJoin,hl,hr]

theorem same_on_names_same_bits (t : Term) {x z y : Bits}
    (same : ∀ n ∈ t.names, x n = z n) : t.bits x y = t.bits z y := by
  induction t with
  | empty => rfl
  | fixed n => rfl
  | free n => exact same n (List.Mem.head _)
  | join l r hl hr =>
    simp only [Term.bits]
    rw [hl (fun n hn => same n (List.mem_append_left _ hn)),
        hr (fun n hn => same n (List.mem_append_right _ hn))]

abbrev Constraints := List (Term × Term)
def claim (x y : Bits) (e : Term × Term) : Bool := !e.1.bits x y || e.2.bits x y
def passes (c : Constraints) (x y : Bits) : Bool := c.all (claim x y)
def fits (c : Constraints) (x y : Rows) : Prop := ∀ e ∈ c, rowLe (e.1.rows x y) (e.2.rows x y)
def roster (c : Constraints) (q : Term × Term) : List Nat :=
  (c ++ [q]).flatMap (fun e => e.1.names ++ e.2.names)

theorem claim_iff (x y : Bits) (e : Term × Term) :
    claim x y e = true ↔ (e.1.bits x y = true → e.2.bits x y = true) := by
  cases l : e.1.bits x y <;> cases r : e.2.bits x y <;> simp [claim,l,r]

theorem local_passes_iff {c : Constraints} {x y : Bits} {r f : Rows} {o : Occurrence}
    (rx : Matches r o x) (fy : Matches f o y) :
    passes c x y = true ↔ ∀ e ∈ c, e.1.rows r f o → e.2.rows r f o := by
  simp only [passes,List.all_eq_true,claim_iff,term_point_semantics rx fy]

theorem checked_copy (c : Constraints) (q : Term × Term) (x y : Bits) :
    ∃ z ∈ enumerateUnionFlags541 (roster c q), passes c z y = passes c x y ∧
      claim z y q = claim x y q := by
  obtain ⟨z,hz,eq⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541 (roster c q) x
  have localEq (p : Term × Term) (hp : p ∈ c ++ [q]) : claim z y p = claim x y p := by
    have get (n : Nat) (h : n ∈ p.1.names ++ p.2.names) : n ∈ roster c q :=
      List.mem_flatMap.mpr ⟨p,hp,h⟩
    unfold claim
    rw [same_on_names_same_bits _ (fun n h => eq n (get n (List.mem_append_left _ h))),
        same_on_names_same_bits _ (fun n h => eq n (get n (List.mem_append_right _ h)))]
  refine ⟨z,hz,?_,localEq q (List.mem_append_right _ (List.Mem.head _))⟩
  apply Bool.eq_iff_iff.mpr
  simp only [passes,List.all_eq_true]
  constructor <;> intro h p hp
  · rw [←localEq p (List.mem_append_left _ hp)]
    exact h p hp
  · rw [localEq p (List.mem_append_left _ hp)]
    exact h p hp

end Yulang.G21OriginalKind535.FixedEffect545
