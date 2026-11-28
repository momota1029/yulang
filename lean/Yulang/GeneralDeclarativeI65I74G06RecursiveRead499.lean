import Yulang.GeneralDeclarativeI65I74G06CompoundWhere498
import Yulang.GeneralDeclarativeWitnessReceipt349

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Equation Read byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalMaterialization (Mode)
open CommonRoleOutermostResolver (All₂)

mutual
/-- A recursive ordinary read certificate supplies physical row indices,
never replacement constructor labels or replacement source expressions. -/
inductive G06ReadWire499 where
  | capture (there back : GeneralDeclarativeWitnessBound349.Path)
  | unary (row source : Nat) (child : G06ReadWire499)
  | binary (row left right : Nat) (first last : G06ReadWire499)
  | app (row : Nat) (children : G06ReadForest499)
/-- The two sequences are ordered: each actual source operand has one wire. -/
inductive G06ReadForest499 where
  | nil
  | cons (source : Nat) (focus : G06ReadWire499) (later : G06ReadForest499)
end

def G06ReadForest499.names : G06ReadForest499 → List Nat
  | .nil => []
  | .cons n _ later => n :: later.names

def checkG06ReadRow499 (s : GeneralDeclarativeHead320.State) (row name : Nat) (rhs : Expr) : Bool :=
  decide (s.equations[row]? = some (⟨name,rhs⟩ : Equation))

theorem checked_g06_read_row_at_exact_index499 {s : GeneralDeclarativeHead320.State} {row name : Nat} {rhs : Expr} :
    checkG06ReadRow499 s row name rhs = true ↔ s.equations[row]? = some ⟨name,rhs⟩ := by
  simp [checkG06ReadRow499]

private theorem rowMember {s name rhs row} (h : checkG06ReadRow499 s row name rhs = true) :
    (⟨name,rhs⟩ : Equation) ∈ s.equations :=
  List.mem_iff_getElem?.mpr ⟨row,checked_g06_read_row_at_exact_index499.mp h⟩

mutual
def checkG06Read499 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (mode : Mode) (name : Nat)
    (code : Expr) (wire : G06ReadWire499) : Bool :=
  match wire, code with
  | .capture there back, .variable binder =>
      let lexical := byMode (capture binder) mode
      GeneralDeclarativeWitnessBound349.check s name lexical there &&
        GeneralDeclarativeWitnessBound349.check s lexical name back
  | .unary ix child sub, .variant tag e =>
      checkG06ReadRow499 s ix name (.variant tag (.variable child)) &&
        checkG06Read499 s capture mode child e sub
  | .binary ix left right l r, .record label first last =>
      checkG06ReadRow499 s ix name (.record label (.variable left) (.variable right)) &&
        (checkG06Read499 s capture mode left first l &&
         checkG06Read499 s capture mode right last r)
  | .binary ix left right l r, .join first last =>
      checkG06ReadRow499 s ix name (.join (.variable left) (.variable right)) &&
        (checkG06Read499 s capture mode left first l &&
         checkG06Read499 s capture mode right last r)
  | .app ix children, .primitive k codes =>
      checkG06ReadRow499 s ix name (.primitive k (children.names.map .variable)) &&
        checkG06ReadForest499 s capture mode codes children
  | .app ix children, .nominal k codes =>
      checkG06ReadRow499 s ix name (.nominal k (children.names.map .variable)) &&
        checkG06ReadForest499 s capture .actual codes children
  | _,_ => false
termination_by structural wire
def checkG06ReadForest499 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (mode : Mode)
    (codes : List Expr) (children : G06ReadForest499) : Bool :=
  match children, codes with
  | .nil, [] => true
  | .cons name focus later, code::codes' =>
      checkG06Read499 s capture mode name code focus &&
        checkG06ReadForest499 s capture mode codes' later
  | _,_ => false
termination_by structural children
end

private theorem all₂_ofFn {A B : Type} {rel : A → B → Prop} {xs : List A} {ys : List B}
    (h : All₂ rel xs ys) :
    ∃ (n : Nat) (source : Fin n → A) (target : Fin n → B),
        xs = List.ofFn source ∧ ys = List.ofFn target ∧ ∀ j, rel (source j) (target j) := by
  induction h with
  | nil =>
    exact ⟨0, Fin.elim0, Fin.elim0, rfl, rfl, fun j => j.elim0⟩
  | @cons srcHead dstHead _ _ first _ ih =>
    obtain ⟨n,s,t,rfl,rfl,each⟩ := ih
    refine ⟨n+1, Fin.cases srcHead s, Fin.cases dstHead t, ?_, ?_, ?_⟩
    · simp [List.ofFn_succ]
    · simp [List.ofFn_succ]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact first
      · simpa using each i

mutual
theorem checked_g06_recursive_read_proves_existing_read499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (mode : Mode) (name : Nat) (code : Expr)
    (w : G06ReadWire499) (ok : checkG06Read499 s capture mode name code w = true) :
    Read s capture mode name code := by
  cases w with
  | capture there back =>
      cases code <;> first | contradiction | skip
      obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
      exact .capture (GeneralDeclarativeWitnessBound349.sound lo)
        (GeneralDeclarativeWitnessBound349.sound hi)
  | unary ix child sub =>
      cases code <;> first | contradiction | skip
      obtain ⟨row, part⟩ := Bool.and_eq_true_iff.mp ok
      exact .variant (rowMember row)
        (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ sub part)
  | binary ix left right l r =>
      cases code <;> first | contradiction | skip
      · obtain ⟨row, children⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp children
        exact .record (rowMember row)
          (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ l a)
          (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ r b)
      · obtain ⟨row, children⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp children
        exact .join (rowMember row)
          (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ l a)
          (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ r b)
  | app ix forest =>
      cases code <;> first | contradiction | skip
      · obtain ⟨row, children⟩ := Bool.and_eq_true_iff.mp ok
        have many := checked_g06_recursive_forest_proves_ordered_reads499 _ _ mode _ forest children
        obtain ⟨_,source,child,src,codes,reads⟩ := all₂_ofFn many
        rw [codes]
        apply Read.primitive source child ?_ reads
        have mem := rowMember row
        rw [src, List.map_ofFn] at mem
        exact mem
      · obtain ⟨row, children⟩ := Bool.and_eq_true_iff.mp ok
        have many := checked_g06_recursive_forest_proves_ordered_reads499 _ _ .actual _ forest children
        obtain ⟨_,source,child,src,codes,reads⟩ := all₂_ofFn many
        rw [codes]
        apply Read.nominal source child ?_ reads
        have mem := rowMember row
        rw [src, List.map_ofFn] at mem
        exact mem
termination_by structural w
theorem checked_g06_recursive_forest_proves_ordered_reads499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (mode : Mode) (codes : List Expr)
    (w : G06ReadForest499) (ok : checkG06ReadForest499 s capture mode codes w = true) :
    All₂ (Read s capture mode) w.names codes := by
  cases w with
  | nil =>
    cases codes <;> first | contradiction | exact .nil
  | cons name node rest =>
    cases codes with
    | nil => contradiction
    | cons code later =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ node head)
        (checked_g06_recursive_forest_proves_ordered_reads499 _ _ _ _ rest tail)
termination_by structural w
end

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
