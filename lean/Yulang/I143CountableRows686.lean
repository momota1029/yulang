import Yulang.I143RequiredParser686
import Yulang.I143MinimalUnion686

/-! For arbitrary predicate rows, even countably many separate
union-closed alternatives are not enough for the disjoint-row atom. -/
namespace Yulang.I143.C686.CountableRows
open Common (Row rowJoin)
open CommonSignedUnionCompilation (Scheme)
open DisjointRows (Disjoint point)
open RowJoinClosure (Relation JoinClosed)

def along (p : Nat → Prop) : Row := fun z => z.2 = [] ∧ p z.1
def apart (p : Nat → Prop) : Row := fun z => z.2 = [] ∧ ¬ p z.1

theorem diagonal_disjoint (p : Nat → Prop) : Disjoint (along p) (apart p) :=
  fun _ h => h.2.2 h.1.2

theorem merged_agrees (branch : Relation) (closed : JoinClosed branch)
    (safe : ∀ A B, branch A B → Disjoint A B) (p q : Nat → Prop)
    (inP : branch (along p) (apart p)) (inQ : branch (along q) (apart q)) (n : Nat) :
    p n ↔ q n := by
  have d := safe _ _ (closed _ _ _ _ inP inQ) (point n)
  exact ⟨fun hp => Classical.byContradiction (fun no =>
    d ⟨Or.inl ⟨rfl,hp⟩,Or.inr ⟨rfl,no⟩⟩),
    fun hq => Classical.byContradiction (fun no =>
    d ⟨Or.inr ⟨rfl,hq⟩,Or.inl ⟨rfl,no⟩⟩)⟩

theorem escape (menu : Nat → Relation) (closed : ∀ i, JoinClosed (menu i))
    (safe : ∀ i A B, menu i A B → Disjoint A B) :
    ∃ p : Nat → Prop, Disjoint (along p) (apart p) ∧
      ∀ i, ¬ menu i (along p) (apart p) := by
  classical
  let hit (i : Nat) := ∃ p : Nat → Prop, menu i (along p) (apart p)
  let chosen (i : Nat) : Nat → Prop :=
    if h : hit i then Classical.choose h else fun _ => False
  let opposite (i : Nat) : Prop := ¬ chosen i i
  refine ⟨opposite,diagonal_disjoint opposite,fun i h => ?_⟩
  have yes : hit i := ⟨opposite,h⟩
  have picked : menu i (along (chosen i)) (apart (chosen i)) := by
    simpa only [chosen,dite_eq_left yes] using Classical.choose_spec yes
  have agree := merged_agrees (menu i) (closed i) (safe i) opposite (chosen i) h picked i
  change (¬ chosen i i) ↔ chosen i i at agree
  have no : ¬ chosen i i := fun z => (agree.mpr z) z
  exact no (agree.mp no)

theorem no_countable_cover (menu : Nat → Relation) (closed : ∀ i, JoinClosed (menu i)) :
    ¬ ∀ A B, Disjoint A B ↔ ∃ i, menu i A B := by
  intro exactMenu
  obtain ⟨p,yes,none⟩ := escape menu closed (fun i A B m => (exactMenu A B).mpr ⟨i,m⟩)
  obtain ⟨i,m⟩ := (exactMenu _ _).mp yes
  exact none i m

theorem no_countable_row_schemes (menu : Nat → Scheme n) (left right : Fin n) :
    ¬ ∀ A B, Disjoint A B ↔ ∃ i, RowSchemeImage.pairImage (menu i) left right A B :=
  no_countable_cover _ (fun i => RowSchemeImage.pair_closed (menu i) left right)

theorem actual_atom_not_countable (menu : Nat → Scheme 2) :
    ¬ ∀ A B : Row,
      (∃ v, CommonEffectPackedClauses.Models MinimalUnion.fixture (Fin.cases A (fun _ => B)) v) ↔
      ∃ i, RowSchemeImage.pairImage (menu i) 0 1 A B := by
  intro h
  apply no_countable_row_schemes menu 0 1
  intro A B
  exact (MinimalUnion.models_exact (Fin.cases A (fun _ => B))).symm.trans (h A B)

end Yulang.I143.C686.CountableRows
