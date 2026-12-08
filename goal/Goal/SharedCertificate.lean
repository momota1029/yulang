import Goal.SharedGroundModel
import Goal.SubtypeWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedCertificate

open SharedGroundModel DuplicationBudget

def lift {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : Ty (Fin (n+1)) p :=
  t.subst (fun _ i => .param i.castSucc)

/-- Read one definition and keep all of its earlier references.
No referenced type is expanded to a tree by this operation. -/
def definition {n : Nat} : Table n → (p : Polarity) → Fin n → Ty (Fin n) p
  | .empty => fun _ i => i.elim0
  | .extend older value => fun p i =>
    if earlier : i.val < _ then lift (definition older p ⟨i.val,earlier⟩)
    else lift (value p)
termination_by structural t => t

theorem previous_definition {n : Nat} (older : Table n) (value : (p : Polarity) → Ty (Fin n) p)
    (p : Polarity) (i : Fin n) :
    definition (.extend older value) p i.castSucc = lift (definition older p i) := by
  simp [definition,i.isLt]

theorem latest_definition {n : Nat} (older : Table n) (value : (p : Polarity) → Ty (Fin n) p)
    (p : Polarity) :
    definition (.extend older value) p (Fin.last n) = lift (value p) := by
  simp [definition]

private theorem lift_expansion {n : Nat} (older : Table n) (value : (p : Polarity) → Ty (Fin n) p)
    {p : Polarity} (code : Ty (Fin n) p) :
    (lift code).subst (expand (.extend older value)) = code.subst (expand older) := by
  unfold lift
  rw [Apply.subst_rename Fin.castSucc (expand (.extend older value)) code]
  congr 1
  funext q i
  exact previous_value older value q i

theorem definition_expands {n : Nat} (t : Table n) (p : Polarity) (i : Fin n) :
    (definition t p i).subst (expand t) = expand t p i := by
  induction t with
  | empty => exact i.elim0
  | @extend n older code ih =>
    by_cases earlier : i.val<n
    · let j : Fin n := ⟨i.val,earlier⟩
      have same : j.castSucc=i := Fin.ext rfl
      rw [← same,previous_definition,lift_expansion,ih,previous_value]
    · have final : i=Fin.last n := Fin.ext (by change i.val = n; have h := i.isLt; omega)
      subst i
      rw [latest_definition,lift_expansion,latest_value]

def readRoot {n : Nat} (t : Table n) {p : Polarity} : Ty (Fin n) p → Ty (Fin n) p
  | .param i => definition t p i
  | code => code

theorem readRoot_expands {n : Nat} (t : Table n) {p : Polarity} (code : Ty (Fin n) p) :
    (readRoot t code).subst (expand t) = code.subst (expand t) := by
  cases code <;> first | rfl | exact definition_expands _ _ _

def equalBound {n : Nat} (t : Table n) : Bound (Fin n) → Bool
  | .subtype p q => decide (readRoot t p = readRoot t q)
  | .accepts _ _ => false

def certify (s : Scheme) (certificate : Table s.parameters) : Bool :=
  (List.finRange s.parameters).all (fun i =>
    decide (definition certificate .demand i = .never)) &&
  s.bounds.all (equalBound certificate)

/-- A certificate mentioning only earlier nodes is checked by symbolic
root equality. Expanded type trees are used only by the correctness
proof, not by the Boolean verifier. Other satisfiable shapes may fail. -/
theorem certificate_sound (s : Scheme) (t : Table s.parameters) (passed : certify s t = true) :
    TypeRelabel.Model s (expand t) := by
  obtain ⟨views,constraints⟩ := Bool.and_eq_true_iff.mp passed
  refine ⟨?_,?_⟩
  · intro i c k q _
    have base : definition t .demand i = .never :=
      of_decide_eq_true (List.all_eq_true.mp views i (by simp))
    have expr := definition_expands t .demand i
    rw [base] at expr
    rw [← expr]
    exact FunctionOrder.neverProbe _ _ _
  · intro b member
    have good := List.all_eq_true.mp constraints b member
    cases b with
    | accepts p d => contradiction
    | subtype l r =>
      have same : readRoot t l = readRoot t r := of_decide_eq_true good
      have same' := congrArg (fun code => code.subst (expand t)) same
      rw [readRoot_expands,readRoot_expands] at same'
      change Subtype (l.subst (expand t)) (r.subst (expand t))
      rw [same']
      exact Order.subtype_refl _

theorem tower_code_zero (n : Nat) : definition (towerTable n) .producer 0 = .unit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change definition (.extend (towerTable n) (branchCode n)) .producer (0 : Fin (n+1)).castSucc = _
    rw [previous_definition,ih]
    rfl

theorem tower_code_next (n : Nat) (i : Fin n) :
    definition (towerTable n) .producer i.succ = branch (.param i.castSucc) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases last : i.val=n
    · have eq : i=Fin.last n := Fin.ext last
      subst i
      have newest : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      rw [newest]
      change definition (.extend (towerTable n) (branchCode n)) .producer (Fin.last (n+1)) = _
      rw [latest_definition]
      rfl
    · let old : Fin n := ⟨i.val,by have h := i.isLt; omega⟩
      have oldEq : old.castSucc=i := Fin.ext rfl
      have succEq : old.succ.castSucc=i.succ := Fin.ext rfl
      rw [← succEq,← oldEq]
      change definition (.extend (towerTable n) (branchCode n)) .producer old.succ.castSucc =
        branch (.param old.castSucc.castSucc)
      rw [previous_definition,ih]
      rfl

theorem tower_code_demand (n : Nat) (i : Fin (n+1)) : definition (towerTable n) .demand i = .never := by
  induction n with
  | zero =>
    have eq : i=Fin.last 0 := Fin.ext (by change i.val = 0; have h := i.isLt; omega)
    subst i
    rfl
  | succ n ih =>
    by_cases final : i.val=n+1
    · have eq : i=Fin.last (n+1) := Fin.ext final
      subst i
      change definition (.extend (towerTable n) (branchCode n)) .demand (Fin.last (n+1)) = _
      rw [latest_definition]
      rfl
    · let old : Fin (n+1) := ⟨i.val,by have h := i.isLt; omega⟩
      have eq : old.castSucc=i := Fin.ext rfl
      rw [← eq]
      change definition (.extend (towerTable n) (branchCode n)) .demand old.castSucc = _
      rw [previous_definition,ih]
      rfl

theorem tower_verified (n : Nat) : certify (binaryScheme n) (towerTable n) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr (fun i _ => decide_eq_true (tower_code_demand n i))
  · apply List.all_eq_true.mpr
    intro bound member
    rcases List.mem_append.mp member with heads | later
    · rcases List.mem_cons.mp heads with rfl | rest
      · exact decide_eq_true (tower_code_zero n)
      · rcases List.mem_cons.mp rest with rfl | no
        · exact decide_eq_true (tower_code_zero n).symm
        · contradiction
    · obtain ⟨i,_,which⟩ := List.mem_flatMap.mp later
      rcases List.mem_cons.mp which with rfl | rest
      · exact decide_eq_true (tower_code_next n i)
      · rcases List.mem_cons.mp rest with rfl | no
        · exact decide_eq_true (tower_code_next n i).symm
        · contradiction

#guard certify (binaryScheme 40) (towerTable 40)
#guard certify (binaryScheme 72) (towerTable 72)

#print axioms definition_expands
#print axioms certificate_sound
#print axioms tower_verified
end Yulang.Goal.SharedCertificate
