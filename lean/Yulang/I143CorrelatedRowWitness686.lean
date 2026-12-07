import Yulang.I143FiniteRowSchemes686

/-! This is a semantic witness format, not a production adapter or a
choice of inference behaviour. Its shared selector is exactly the
coupling missing from independently instantiable row alternatives. -/
namespace Yulang.I143.C686.CorrelatedRowWitness
open Common (Row Occurrence rowLe rowJoin)
open DisjointRows (Disjoint)
open RowJoinClosure (JoinClosed)

def left (s A : Row) : Row := fun p => s p ∧ A p
def right (s B : Row) : Row := fun p => ¬ s p ∧ B p

structure Parameters where
  select : Row
  leftSeed : Row
  rightSeed : Row

def output (p : Parameters) : Fin 2 → Row :=
  Fin.cases (left p.select p.leftSeed) (fun _ => right p.select p.rightSeed)

theorem sound (p : Parameters) : Disjoint (output p 0) (output p 1) :=
  fun _ h => h.2.1 h.1.1

theorem partition (A B s : Row) :
    ((∃ l r, left s l = A ∧ right s r = B)) ↔
      rowLe A s ∧ rowLe B (fun p => ¬ s p) := by
  constructor
  · rintro ⟨l,r,rfl,rfl⟩
    exact ⟨fun _ h => h.1,fun _ h => h.1⟩
  · rintro ⟨a,b⟩
    refine ⟨A,B,?_,?_⟩
    · funext p
      exact propext ⟨And.right,fun hit => ⟨a p hit,hit⟩⟩
    · funext p
      exact propext ⟨And.right,fun hit => ⟨b p hit,hit⟩⟩

theorem between (A B : Row) :
    Disjoint A B ↔ ∃ s : Row, rowLe A s ∧ rowLe B (fun p => ¬ s p) :=
  ⟨fun d => ⟨A,Common.rowLe_refl _,fun p b a => d p ⟨a,b⟩⟩,
    fun ⟨_,a,b⟩ p h => b p h.2 (a p h.1)⟩

theorem retraction (A B : Row) (d : Disjoint A B) :
    output ⟨A,A,B⟩ = (Fin.cases A (fun _ => B) : Fin 2 → Row) := by
  have l : left A A = A := by
    funext p
    exact propext ⟨And.left,fun h => ⟨h,h⟩⟩
  have r : right A B = B := by
    funext p
    exact propext ⟨And.right,fun h => ⟨fun a => d p ⟨a,h⟩,h⟩⟩
  unfold output
  rw [l,r]

theorem image_exact (A B : Row) :
    Disjoint A B ↔ ∃ p : Parameters, output p 0 = A ∧ output p 1 = B := by
  constructor
  · intro d
    exact ⟨⟨A,A,B⟩,congrFun (retraction A B d) (0 : Fin 2),
      congrFun (retraction A B d) (1 : Fin 2)⟩
  · rintro ⟨p,rfl,rfl⟩
    exact sound p

theorem packed_instance (A B : Row) :
    (∃ v, CommonEffectPackedClauses.Models MinimalUnion.fixture (Fin.cases A (fun _ => B)) v) ↔
      ∃ p : Parameters, output p 0 = A ∧ output p 1 = B :=
  (show _ ↔ Disjoint A B from MinimalUnion.models_exact (Fin.cases A (fun _ => B))).trans (image_exact A B)

-- Independent unary projections erase precisely the coupling needed above.
theorem unary_projection (A : Row) :
    (∃ p, output p 0 = A) ∧ ∃ p, output p 1 = A := by
  have first : Disjoint A Common.rowEmpty := fun _ h => h.2
  have second : Disjoint Common.rowEmpty A := fun _ h => h.1
  obtain ⟨p,l,_⟩ := (image_exact _ _).mp first
  obtain ⟨q,_,r⟩ := (image_exact _ _).mp second
  exact ⟨⟨p,l⟩,⟨q,r⟩⟩

theorem independent_projection_fails :
    ∃ A B : Row, (∃ p, output p 0 = A) ∧ (∃ p, output p 1 = B) ∧
      ¬ (∃ p, output p 0 = A ∧ output p 1 = B) := by
  let seed := DisjointRows.left 0
  refine ⟨seed,seed,(unary_projection seed).1,(unary_projection seed).2,fun h => ?_⟩
  exact (image_exact seed seed).mpr h (DisjointRows.point 0) ⟨rfl,rfl⟩

end Yulang.I143.C686.CorrelatedRowWitness
