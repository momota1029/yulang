import Yulang.I143RowJoinClosure686

namespace Yulang.I143.C686.DisjointRows
open Common (Row Occurrence rowEmpty rowLe rowJoin)
open C681.Rectangles (T)
open CommonFinite (ProducerLeAt)
open RowJoinClosure (Relation JoinClosed)
open C685.RowSeparator (inner)

def Disjoint (A B : Row) : Prop := ∀ p, ¬ (A p ∧ B p)

def paired (A B : Row) : T :=
  .union (.arrow .bottom A .top rowEmpty) (.arrow .bottom B .top rowEmpty)

theorem symbolic_inputs (A B : Row) :
    SymbolicShell.Requirements (paired A B) rowEmpty rowEmpty ↔ Disjoint A B := by
  constructor
  · intro h p yes
    exact h.input p yes
  · intro h
    exact ⟨rfl,fun p yes => h p yes,fun _ _ member => member⟩

theorem arrow_exact (A B : Row) (d r : Nat) :
    ProducerLeAt rowLe r (Common.observeTy d (inner rowEmpty)) (paired A B) ↔ Disjoint A B := by
  rw [SymbolicDomain.exact,symbolic_inputs]
  have shape : SymbolicDomain.shapeChecks (paired A B) d r = true := by
    cases r <;> cases d <;> rfl
  simp [shape]

theorem atom_at (A B : Row) (r : Nat) :
    ProducerLeAt rowLe r (.arrow .top rowEmpty .bottom rowEmpty)
      (paired A B) ↔ Disjoint A B :=
  (SymbolicShell.exact _ _ _ _).trans (symbolic_inputs A B)

def point (n : Nat) : Occurrence := (n,[])
def left (n : Nat) : Row := fun p => p = point n
def right (n : Nat) : Row := fun p => p.2 = [] ∧ p.1 < n

theorem right_finite (n : Nat) :
    right n = fun p => p ∈ (List.range n).map point := by
  funext p
  apply propext
  constructor
  · rintro ⟨hs,hn⟩
    exact List.mem_map.mpr ⟨p.1,List.mem_range.mpr hn,Prod.ext rfl hs.symm⟩
  · intro h
    obtain ⟨m,mh,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,List.mem_range.mp mh⟩

theorem each_disjoint (i : Nat) : Disjoint (left i) (right i) := by
  rintro p ⟨yes,inRight⟩
  change p = point i at yes
  subst p
  exact (Nat.lt_irrefl i) inRight.2

theorem cross (i j : Nat) (different : i ≠ j) :
    ¬ Disjoint (rowJoin (left i) (left j)) (rowJoin (right i) (right j)) := by
  intro h
  rcases Nat.lt_or_gt_of_ne different with small | large
  · exact h (point i) ⟨Or.inl rfl,Or.inr ⟨rfl,small⟩⟩
  · exact h (point j) ⟨Or.inr rfl,Or.inl ⟨rfl,large⟩⟩

theorem branch_one (p : Relation) (closed : JoinClosed p)
    (safe : ∀ a b, p a b → Disjoint a b) (i j : Nat)
    (hasI : p (left i) (right i)) (hasJ : p (left j) (right j)) : i = j := by
  by_cases known : i = j
  · exact known
  · exact False.elim (cross i j known (safe _ _ (closed _ _ _ _ hasI hasJ)))

theorem escape (menu : List Relation) (closed : ∀ p ∈ menu, JoinClosed p)
    (safe : ∀ p ∈ menu, ∀ a b, p a b → Disjoint a b) (bound : Nat) :
    ∃ n, bound ≤ n ∧ ∀ p ∈ menu, ¬ p (left n) (right n) := by
  classical
  induction menu generalizing bound with
  | nil => exact ⟨bound,Nat.le_refl _,fun _ m => by cases m⟩
  | cons p ps ih =>
    have tail k := ih (fun q m => closed q (List.mem_cons_of_mem _ m))
      (fun q m => safe q (List.mem_cons_of_mem _ m)) k
    by_cases hit : ∃ i, p (left i) (right i)
    · obtain ⟨i,yes⟩ := hit
      obtain ⟨n,big,nobody⟩ := tail (max bound (i+1))
      have b : bound ≤ n := Nat.le_trans (Nat.le_max_left _ _) big
      have greater : i < n := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right _ _) big)
      refine ⟨n,b,fun q m h => ?_⟩
      rcases List.mem_cons.mp m with same | mt
      · subst q
        exact (Nat.ne_of_lt greater)
          (branch_one p (closed p List.mem_cons_self) (safe p List.mem_cons_self) i n yes h)
      · exact nobody q mt h
    · obtain ⟨n,b,notTail⟩ := tail bound
      refine ⟨n,b,fun q m h => ?_⟩
      rcases List.mem_cons.mp m with rfl | mt
      · exact hit ⟨n,h⟩
      · exact notTail q mt h

theorem no_finite_cover (menu : List Relation) (closed : ∀ p ∈ menu, JoinClosed p) :
    ¬ ∀ a b, Disjoint a b ↔ ∃ p ∈ menu, p a b := by
  intro proposed
  have safe : ∀ p ∈ menu, ∀ a b, p a b → Disjoint a b :=
    fun p m a b holds => (proposed a b).mpr ⟨p,m,holds⟩
  obtain ⟨n,_,outside⟩ := escape menu closed safe 0
  obtain ⟨p,m,yes⟩ := (proposed _ _).mp (each_disjoint n)
  exact outside p m yes

structure ProjectedClause where
  scopes : Nat
  inputs : Nat
  problem : CommonSignedUnionCompilation.Problem scopes inputs
  left : Fin inputs
  right : Fin inputs

def ProjectedClause.relation (c : ProjectedClause) : Relation :=
  RowJoinClosure.projected c.problem c.left c.right

theorem no_row_only_elimination (menu : List ProjectedClause) (d r : Nat) :
    ¬ ∀ A B, ProducerLeAt rowLe r (Common.observeTy d (inner rowEmpty)) (paired A B) ↔
      ∃ clause ∈ menu, clause.relation A B := by
  intro exactMenu
  apply no_finite_cover (menu.map ProjectedClause.relation)
  · intro p m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    exact RowJoinClosure.projected_closed c.problem c.left c.right
  · intro A B
    rw [← arrow_exact A B d r,exactMenu]
    constructor
    · rintro ⟨c,m,truth⟩
      exact ⟨c.relation,List.mem_map.mpr ⟨c,m,rfl⟩,truth⟩
    · rintro ⟨p,m,truth⟩
      obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨c,mem,truth⟩

end Yulang.I143.C686.DisjointRows
