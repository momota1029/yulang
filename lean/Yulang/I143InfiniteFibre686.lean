import Yulang.I143ConflictFibres686

/-! A one-key signed loop can force an unbounded fibre.  The finite
support checker may reject every proposed support even though the
original signed graph and overlap condition have a model. -/
namespace Yulang.I143.C686.InfiniteFibre
open Common (Occurrence Row)
open CommonSignedFlowFamily (Action)
open CommonSignedChoiceSolver (Problem)
open CommonEffectRequestGeneration (Permission)
open ConflictWitness (Legal collision)
open FiniteConflictSolve (supported)
open ConflictFibres (hasWitness hasWitness_exact)
open C681.AdaptiveTags (next next_fresh)

def occ (n : Nat) : Occurrence := (11,[Int.ofNat n])
def loop (permission : Permission) : Problem 2 :=
  ⟨[⟨0,.shift 0 permission 1,[0]⟩],[(0,occ 0)]⟩

def unbounded : Problem 2 := loop (.only [])
def infiniteRows (i : Fin 2) : Row := fun _ => i = 0

theorem infiniteModel : unbounded.Models infiniteRows ∧ Legal collision infiniteRows := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c listed u v seen run
    obtain rfl := List.mem_singleton.mp listed
    exact ⟨0,List.mem_cons_self,rfl⟩
  · intro seed listed
    obtain rfl := List.mem_singleton.mp listed
    rfl
  · intro e h o yes
    obtain rfl := List.mem_singleton.mp h
    exact (by decide : (1 : Fin 2) ≠ 0) yes.2

theorem generates (R : Fin 2 → Row) (m : unbounded.Models R) (n : Nat) : R 0 (occ n) := by
  induction n with
  | zero => exact m.2 _ List.mem_cons_self
  | succ n ih =>
    have step : (Action.shift 0 (.only []) 1).run (occ n) = some (occ (n+1)) := by
      rfl
    obtain ⟨slot,hit,yes⟩ := m.1 _ List.mem_cons_self _ _ ih step
    obtain rfl := List.mem_singleton.mp hit
    exact yes

def size (o : Occurrence) : Nat := (o.2.headD 0).natAbs

theorem no_finite_support (R : Fin 2 → Row) (m : unbounded.Models R)
    (U : List Occurrence) : ¬ supported U R := by
  intro bounded
  let k := next (U.map size)
  have h : occ k ∈ U := bounded 0 (occ k) (generates R m k)
  have seq : k ∈ U.map size := List.mem_map.mpr ⟨occ k,h,rfl⟩
  exact next_fresh _ seq

theorem every_finite_check_fails (U : List Occurrence) :
    hasWitness unbounded collision U = false := by
  cases c : hasWitness unbounded collision U
  · rfl
  · obtain ⟨R,h,_,w⟩ := (hasWitness_exact _ _ _).mp c
    exact False.elim (no_finite_support R h U w)

theorem permission_control : hasWitness (loop .all) collision [occ 0] = true := rfl

end Yulang.I143.C686.InfiniteFibre
