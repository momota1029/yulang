import Yulang.I143RowBoundaryActual686

namespace Yulang.I143.C686.RowSchemeImage
open Common (Row rowJoin)
open CommonSignedChoiceSolver (Problem instantiateRows checkHeads)
open CommonSignedChoiceDecision (check)
open RowJoinClosure (merge Relation JoinClosed)

/-- Bad literal seeds are discarded by the existing allocator. This
normalization changes no instantiated rows, even for a raw scheme not
returned by solve. -/
def active (p : Problem n) : Problem n :=
  ⟨p.clauses,p.heads.filter (fun q => check p.clauses q.1 q.2)⟩

theorem active_checked (p : Problem n) : checkHeads (active p) = true := by
  apply List.all_eq_true.mpr
  intro seed present
  exact (List.mem_filter.mp present).2

theorem active_same (p : Problem n) (a : Fin n → Row) :
    instantiateRows p a = instantiateRows (active p) a := by
  funext slot occurrence
  apply propext
  constructor
  · rintro ⟨start,point,safe,via,path⟩
    exact ⟨start,point,safe,via.elim Or.inl (fun h => Or.inr (List.mem_filter.mpr ⟨h,safe⟩)),path⟩
  · rintro ⟨start,point,safe,via,path⟩
    exact ⟨start,point,safe,via.elim Or.inl (fun h => Or.inr (List.mem_filter.mp h).1),path⟩

theorem image_exact (p : Problem n) (a : Fin n → Row) :
    (∃ q, instantiateRows p q = a) ↔ (active p).Models a := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [active_same]
    exact CommonSignedChoiceSolver.instantiate_models _ q (active_checked p)
  · intro h
    exact ⟨a,(active_same p a).trans (CommonSignedChoiceSolver.model_retraction _ a h)⟩

theorem model_merge (p : Problem n) (a b : Fin n → Row) :
    p.Models a → p.Models b → p.Models (merge a b) := by
  intro h g
  refine ⟨?_,fun q m => Or.inl (h.2 q m)⟩
  intro c mc source target present runs
  rcases present with ha | hb
  · obtain ⟨o,mo,out⟩ := h.1 c mc source target ha runs
    exact ⟨o,mo,Or.inl out⟩
  · obtain ⟨o,mo,out⟩ := g.1 c mc source target hb runs
    exact ⟨o,mo,Or.inr out⟩

theorem image_merge (p : Problem n) (a b : Fin n → Row) :
    ∃ c, instantiateRows p c =
      merge (instantiateRows p a) (instantiateRows p b) :=
  (image_exact _ _).mpr (model_merge _ _ _
    ((image_exact _ _).mp ⟨a,rfl⟩) ((image_exact _ _).mp ⟨b,rfl⟩))

open CommonSignedUnionCompilation (Scheme)

theorem projected_merge (p : Scheme n) (a b : Fin p.slots → Row) :
    ∃ c, p.instantiate c = merge (p.instantiate a) (p.instantiate b) := by
  obtain ⟨c,eq⟩ := image_merge p.rows a b
  refine ⟨c,?_⟩
  change instantiateRows p.rows c ∘ p.input = _
  rw [eq]
  rfl

def pairImage (p : Scheme n) (left right : Fin n) : Relation :=
  fun A B => ∃ a, p.instantiate a left = A ∧ p.instantiate a right = B

theorem pair_closed (p : Scheme n) (left right : Fin n) : JoinClosed (pairImage p left right) := by
  rintro A B C D ⟨a,al,ar⟩ ⟨b,bl,br⟩
  obtain ⟨c,eq⟩ := projected_merge p a b
  exact ⟨c,by rw [eq,merge,al,bl],by rw [eq,merge,ar,br]⟩

theorem no_finite_row_schemes (menu : List (Scheme n)) (left right : Fin n) :
    ¬ ∀ A B, DisjointRows.Disjoint A B ↔ ∃ p ∈ menu, pairImage p left right A B := by
  intro cover
  apply DisjointRows.no_finite_cover (menu.map (fun p => pairImage p left right))
  · intro p m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    exact pair_closed q left right
  · intro A B
    rw [cover A B]
    constructor
    · rintro ⟨p,m,h⟩
      exact ⟨_,List.mem_map.mpr ⟨p,m,rfl⟩,h⟩
    · rintro ⟨p,m,h⟩
      obtain ⟨q,found,rfl⟩ := List.mem_map.mp m
      exact ⟨q,found,h⟩

end Yulang.I143.C686.RowSchemeImage
