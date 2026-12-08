import Goal.DuplicationBudget
import Goal.FiniteNames

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedGroundModel

open GroundCheck

/-- Each local definition refers only to older entries. This is a
representation of finite types, not an extension by recursive types. -/
inductive Table : Nat → Type where
  | empty : Table 0
  | extend {n : Nat} (previous : Table n)
      (value : (p : Polarity) → Ty (Fin n) p) : Table (n+1)

def expand {n : Nat} : Table n → Lexical.Assignment n
  | .empty => fun _ i => i.elim0
  | .extend older definition =>
    fun p i => if earlier : i.val < _ then expand older p ⟨i.val,earlier⟩
      else (definition p).subst (expand older)
termination_by structural t => t

theorem previous_value {n : Nat} (older : Table n) (code : (p : Polarity) → Ty (Fin n) p)
    (p : Polarity) (i : Fin n) :
    expand (.extend older code) p i.castSucc = expand older p i := by
  have found : i.val<n := i.isLt
  simp [expand,found]

theorem latest_value {n : Nat} (older : Table n) (code : (p : Polarity) → Ty (Fin n) p)
    (p : Polarity) :
    expand (.extend older code) p (Fin.last n) = (code p).subst (expand older) := by
  simp [expand]

def codeSize {n : Nat} : Table n → Nat
  | .empty => 0
  | .extend prior value => codeSize prior+nodeCount (value .producer)+nodeCount (value .demand)
termination_by structural t => t

def baseCode (p : Polarity) : Ty (Fin 0) p :=
  match p with | .producer => .unit | .demand => .never

def branchCode (n : Nat) (p : Polarity) : Ty (Fin (n+1)) p :=
  match p with
  | .producer => DuplicationBudget.branch (.param (Fin.last n))
  | .demand => .never

def towerTable : (n : Nat) → Table (n+1)
  | 0 => .extend .empty baseCode
  | n+1 => .extend (towerTable n) (branchCode n)

theorem tower_table_producer (n : Nat) (i : Fin (n+1)) :
    expand (towerTable n) .producer i = DuplicationBudget.tree i.val := by
  induction n with
  | zero =>
    have equal : i = Fin.last 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rfl
  | succ n ih =>
    by_cases last : i.val=n+1
    · have e : i=Fin.last (n+1) := Fin.ext last
      subst i
      change expand (.extend (towerTable n) (branchCode n)) .producer (Fin.last (n+1)) =
        DuplicationBudget.tree (n+1)
      rw [latest_value]
      change DuplicationBudget.branch (expand (towerTable n) .producer (Fin.last n)) = _
      rw [ih]
      rfl
    · let old : Fin (n+1) := ⟨i.val,by have h := i.isLt; omega⟩
      have e : old.castSucc=i := Fin.ext rfl
      rw [← e]
      change expand (.extend (towerTable n) (branchCode n)) .producer old.castSucc =
        DuplicationBudget.tree old.val
      rw [previous_value,ih]

theorem tower_table_demand (n : Nat) (i : Fin (n+1)) :
    expand (towerTable n) .demand i = .never := by
  induction n with
  | zero =>
    have equal : i = Fin.last 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rfl
  | succ n ih =>
    by_cases last : i.val=n+1
    · have e : i=Fin.last (n+1) := Fin.ext last
      subst i
      change expand (.extend (towerTable n) (branchCode n)) .demand (Fin.last (n+1)) = _
      rw [latest_value]
      rfl
    · let old : Fin (n+1) := ⟨i.val,by have h := i.isLt; omega⟩
      have e : old.castSucc=i := Fin.ext rfl
      rw [← e]
      change expand (.extend (towerTable n) (branchCode n)) .demand old.castSucc = _
      rw [previous_value,ih]

theorem tower_table_size (n : Nat) : codeSize (towerTable n) = 7*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [towerTable,codeSize,branchCode,DuplicationBudget.branch,nodeCount,fieldCount,ih]
    omega

theorem tower_table_expansion (n : Nat) :
    nodeCount (expand (towerTable n) .producer (Fin.last n))+4 = 5*2^n := by
  rw [tower_table_producer]
  exact DuplicationBudget.tree_size n

/-- A linear-size shared representation expands to a genuine model
of the same exponential tree benchmark. None of this is a small-model
bound on arbitrary emitted packets or a speed claim for expansion. -/
theorem tower_table_is_model (n : Nat) :
    TypeRelabel.Model (DuplicationBudget.binaryScheme n) (expand (towerTable n)) := by
  refine ⟨?_,?_⟩
  · intro i c k q _
    let j : Fin (n+1) := i
    change q.holdsAt c k (expand (towerTable n) .demand j)
    rw [tower_table_demand n j]
    exact FunctionOrder.neverProbe c k q
  · intro b seen
    have fixed := tower_table_producer n
    rcases List.mem_append.mp seen with top | later
    · rcases List.mem_cons.mp top with rfl | rest
      · change Subtype (expand (towerTable n) .producer 0) (.unit : MonoTy)
        rw [fixed]
        exact Order.subtype_refl _
      · rcases List.mem_cons.mp rest with rfl | no
        · change Subtype (.unit : MonoTy) (expand (towerTable n) .producer 0)
          rw [fixed]
          exact Order.subtype_refl _
        · contradiction
    · obtain ⟨i,_,rows⟩ := List.mem_flatMap.mp later
      rcases List.mem_cons.mp rows with rfl | other
      · change Subtype (expand (towerTable n) .producer i.succ)
          (DuplicationBudget.branch (expand (towerTable n) .producer i.castSucc))
        rw [fixed,fixed]
        exact Order.subtype_refl _
      · rcases List.mem_cons.mp other with rfl | no
        · change Subtype (DuplicationBudget.branch (expand (towerTable n) .producer i.castSucc))
            (expand (towerTable n) .producer i.succ)
          rw [fixed,fixed]
          exact Order.subtype_refl _
        · contradiction

#print axioms tower_table_size
#print axioms tower_table_expansion
#print axioms tower_table_is_model
end Yulang.Goal.SharedGroundModel
