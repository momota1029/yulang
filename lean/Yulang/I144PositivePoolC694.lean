import Yulang.I144GroundHandlerDiagnosticsC693

namespace Yulang.I144.C694
open Core.PresenceGeneration (TyTerm CompTerm Comp RowTerm)
open CommonEffectRequestGeneration (Computation localEnv)

abbrev Closed := TyTerm Empty
def eval (a : Closed) : Common.Ty := a.eval Common.model Empty.elim

def plug (l : Fin n → Closed) : Empty ⊕ Fin n → CompTerm Empty
  | .inl x => x.elim
  | .inr i => ⟨l i,.empty⟩

def close (l : Fin n → Closed) (a : TyTerm (Empty ⊕ Fin n)) : Closed :=
  a.subst (plug l)

theorem eval_close (l : Fin n → Closed) (a : TyTerm (Empty ⊕ Fin n)) :
    eval (close l a) = a.eval Common.model (localEnv Empty.elim (fun i => eval (l i))) := by
  unfold eval close
  rw [TyTerm.eval_subst]
  congr 1
  funext e
  cases e with
  | inl x => exact x.elim
  | inr x => rfl

def enumerate (pool : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m+1 => pool.flatMap fun x => (enumerate pool m).map (Fin.cases x)

theorem in_enumerate (pool : List α) (m : Nat) (f : Fin m → α) :
    f ∈ enumerate pool m ↔ ∀ i, f i ∈ pool := by
  induction m with
  | zero =>
    have only : f = Fin.elim0 := funext fun i => Fin.elim0 i
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; simp [enumerate,only]
  | succ m ih =>
    simp only [enumerate,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨a,ha,g,hg,rfl⟩ i
      exact Fin.cases ha (ih g |>.mp hg) i
    · intro all
      refine ⟨f 0,all 0,fun j => f j.succ,(ih _).mpr (fun j => all j.succ),?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private theorem sum_nat_constant (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_succ,Nat.add_comm]

theorem length_enumerate (pool : List α) (m : Nat) :
    (enumerate pool m).length = pool.length ^ m := by
  induction m with
  | zero => simp [enumerate]
  | succ m ih =>
    simp [enumerate,List.length_flatMap,ih,sum_nat_constant,Nat.pow_succ]

def choices (cut : Nat) (pool : List α) (m : Nat) : List (Fin m → α) :=
  if m ≤ cut then enumerate pool m else []

theorem choices_exact_when_small (pool : List α) (cut m : Nat) (h : m ≤ cut) (f : Fin m → α) :
    f ∈ choices cut pool m ↔ ∀ i, f i ∈ pool := by
  simpa [choices,h] using in_enumerate pool m f

theorem choices_large_empty (pool : List α) (cut m : Nat) (h : cut < m) :
    choices cut pool m = [] := by simp [choices,Nat.not_le.mpr h]

def templates : List Closed :=
  [.bottom,.base .unit,.base .bool,.base .int,.exactEmpty,.emptyRecord,.top]

def subterms : Closed → List Closed
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    a :: b :: (subterms a ++ subterms b)
  | .arrow a _ b _ => a :: b :: (subterms a ++ subterms b)
  | .required _ a | .variant _ a => a :: subterms a
  | _ => []

def forPayload (a : Closed) : List Closed :=
  (a::subterms a ++ templates).eraseDups

end Yulang.I144.C694
