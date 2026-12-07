import Yulang.I143FiniteConflictSolve686

/-! Signed actions never change the operation key. Even in the
presence of pointwise overlap exclusions, finite support checking can
therefore be split by operation key without dropping head constraints. -/
namespace Yulang.I143.C686.ConflictFibres
open Common (Occurrence Row)
open CommonSignedChoiceSolver (Problem)
open ConflictWitness (Edge Legal)
open SchemeKeyBoundary (action_key)
open FiniteConflictSolve (supported solve extract_exact)
open FiniteConflictCheck (rows)

def headFibre (p : Problem n) (k : Nat) : Problem n :=
  ⟨p.clauses,p.heads.filter (fun s => s.2.1 == k)⟩

def fibre (U : List Occurrence) (k : Nat) : List Occurrence :=
  U.filter fun o => o.1 == k

theorem fibre_mem (U : List Occurrence) (k : Nat) (o : Occurrence) :
    o ∈ fibre U k ↔ o ∈ U ∧ o.1 = k := by
  simp [fibre]

def restrict (R : Fin n → Row) (k : Nat) : Fin n → Row :=
  fun i o => R i o ∧ o.1 = k

def glue (R : Nat → Fin n → Row) : Fin n → Row :=
  fun i o => R o.1 i o

theorem project (p : Problem n) (edges : List (Edge n)) (U : List Occurrence)
    (R : Fin n → Row) (m : p.Models R) (valid : Legal edges R) (within : supported U R) (k : Nat) :
    (headFibre p k).Models (restrict R k) ∧ Legal edges (restrict R k) ∧ supported (fibre U k) (restrict R k) := by
  refine ⟨⟨?_,?_⟩,?_,fun i o h => (fibre_mem U k o).mpr ⟨within i o h.1,h.2⟩⟩
  · intro c member u v h run
    obtain ⟨dest,yes,r⟩ := m.1 c member u v h.1 run
    exact ⟨dest,yes,r,(action_key c.action u v run).symm.trans h.2⟩
  · intro head h
    obtain ⟨old,kEq⟩ := List.mem_filter.mp h
    exact ⟨m.2 head old,beq_iff_eq.mp kEq⟩
  · rintro c present o ⟨a,b⟩
    exact valid c present o ⟨a.1,b.1⟩

theorem combine (p : Problem n) (edges : List (Edge n)) (U : List Occurrence)
    (R : Nat → Fin n → Row) (pieces : ∀ k, (headFibre p k).Models (R k) ∧ Legal edges (R k) ∧
      supported (fibre U k) (R k)) :
    p.Models (glue R) ∧ Legal edges (glue R) ∧ supported U (glue R) := by
  refine ⟨⟨?_,?_⟩,?_,fun i o h => ((fibre_mem U o.1 o).mp ((pieces o.1).2.2 i o h)).1⟩
  · intro c member u v h run
    obtain ⟨j,hit,ok⟩ := (pieces u.1).1.1 c member u v h run
    exact ⟨j,hit,by unfold glue; rw [← action_key c.action u v run]; exact ok⟩
  · intro s fromP
    exact (pieces s.2.1).1.2 s (List.mem_filter.mpr ⟨fromP,beq_iff_eq.mpr rfl⟩)
  · intro e yes o bad
    exact (pieces o.1).2.1 e yes o bad

def keyCover (U : List Occurrence) (p : Problem n) : Prop :=
  ∀ seed ∈ p.heads, seed.2.1 ∈ U.map Prod.fst

theorem empty_piece (p : Problem n) (edges : List (Edge n)) (U : List Occurrence)
    (covered : keyCover U p) (k : Nat) (missing : k ∉ U.map Prod.fst) :
    (headFibre p k).Models (fun _ _ => False) ∧ Legal edges (fun _ _ => False) ∧
      supported (fibre U k) (fun (_ : Fin n) _ => False) := by
  refine ⟨⟨fun _ _ _ _ prior => False.elim prior,?_⟩,fun _ _ _ h => h.1,fun _ _ => False.elim⟩
  intro head h
  obtain ⟨old,key⟩ := List.mem_filter.mp h
  have eq : head.2.1 = k := beq_iff_eq.mp key
  exact missing (eq ▸ covered head old)

theorem exists_exact (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) :
    (∃ R, p.Models R ∧ Legal edges R ∧ supported U R) ↔
      keyCover U p ∧ ∀ k ∈ U.map Prod.fst, ∃ S, S ∈ solve (fibre U k) (headFibre p k) edges := by
  constructor
  · rintro ⟨R,h,v,w⟩
    refine ⟨fun s mem => List.mem_map.mpr ⟨s.2,w s.1 s.2 (h.2 s mem),rfl⟩,?_⟩
    intro k _
    obtain ⟨S,m,_⟩ := (extract_exact (fibre U k) (headFibre p k) edges (restrict R k)).mp
      (project p edges U R h v w k)
    exact ⟨S,m⟩
  · rintro ⟨cover,perKey⟩
    classical
    let R (k : Nat) : Fin n → Row :=
      if h : k ∈ U.map Prod.fst then rows (Classical.choose (perKey k h)) else fun _ _ => False
    refine ⟨glue R,combine p edges U R ?_⟩
    intro k
    by_cases h : k ∈ U.map Prod.fst
    · simp only [R,dite_eq_left h]
      exact FiniteConflictSolve.sound _ _ _ _ (Classical.choose_spec (perKey k h))
    · simp only [R,dite_eq_right h]
      exact empty_piece p edges U cover k h

end Yulang.I143.C686.ConflictFibres

namespace Yulang.I143.C686.ConflictFibres

open Common (Occurrence)
open CommonSignedChoiceSolver (Problem)
open ConflictWitness (Edge Legal)
open FiniteConflictSolve (supported solve)

def hasWitness (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) : Bool :=
  (p.heads.all (fun s => (U.map Prod.fst).contains s.2.1)) &&
    ((U.map Prod.fst).all fun k => !(solve (fibre U k) (headFibre p k) edges).isEmpty)

theorem hasWitness_exact (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) :
    hasWitness p edges U = true ↔ ∃ R, p.Models R ∧ Legal edges R ∧ supported U R := by
  rw [exists_exact]
  unfold hasWitness keyCover
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  apply and_congr
  · exact ⟨fun h s m => List.contains_iff_mem.mp (h s m),fun h s m => List.contains_iff_mem.mpr (h s m)⟩
  · have nonempty {α : Type} (xs : List α) : !xs.isEmpty = true ↔ ∃ x, x ∈ xs := by
      cases xs with
      | nil => simp
      | cons a as => exact ⟨fun _ => ⟨a,List.mem_cons_self⟩,fun _ => rfl⟩
    exact ⟨fun h k mem => (nonempty _).mp (h k mem),fun h k mem => (nonempty _).mpr (h k mem)⟩

end Yulang.I143.C686.ConflictFibres
