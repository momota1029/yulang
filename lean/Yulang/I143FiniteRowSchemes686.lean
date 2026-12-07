import Yulang.I143FiniteRowPartition686

namespace Yulang.I143.C686.FiniteRowSchemes
open Common (Row Occurrence)
open CommonSignedChoicePreparation (Clause)
open CommonSignedChoiceSolver (Problem)
open CommonSignedUnionCompilation (Scheme)
open CommonSignedFlowFamily (captured Action)
open DisjointRows (Disjoint)
open FiniteRowPartition
open RowSchemeImage (pairImage active)

def keyList (s : Bool) (b : List Bool) : List Nat :=
  (List.range b.length).filter (fun k => b[k]? == some s)

theorem keys_exact (s : Bool) (b : List Bool) (k : Nat) :
    k ∈ keyList s b ↔ b[k]? = some s := by
  simp only [keyList,List.mem_filter,List.mem_range,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨(sector_limited s b (k,[]) ⟨rfl,h⟩).2,h⟩⟩

def restrict (i : Fin 2) (L : List Nat) : Clause 2 := ⟨i,.residual L,[]⟩
def scheme (b : List Bool) : Scheme 2 :=
  ⟨2,id,⟨[restrict 0 (keyList true b),restrict 1 (keyList false b)],[]⟩⟩

theorem restrict_exact (i : Fin 2) (L : List Nat) (R : Fin 2 → Row) :
    (∀ source target, R (restrict i L).source source →
      (restrict i L).action.run source = some target →
      ∃ slot ∈ (restrict i L).targets, R slot target) ↔
    ∀ p, R i p → captured L p = true := by
  constructor
  · intro condition p h
    cases test : captured L p with
    | false =>
      have allowed : (restrict i L).action.run p = some p := by simp [restrict,Action.run,test]
      obtain ⟨_,no,_⟩ := condition p p h allowed
      cases no
    | true => rfl
  · intro h p target present run
    have yes := h p present
    simp [restrict,Action.run,yes] at run

theorem pair_exact (b : List Bool) (A B : Row) :
    pairImage (scheme b) 0 1 A B ↔
      (∀ p, A p → captured (keyList true b) p = true) ∧
      (∀ p, B p → captured (keyList false b) p = true) := by
  have semantics (R : Fin 2 → Row) : (active (scheme b).rows).Models R ↔
      (∀ p, R 0 p → captured (keyList true b) p = true) ∧
      (∀ p, R 1 p → captured (keyList false b) p = true) := by
    change CommonSignedChoicePreparation.Models [restrict 0 (keyList true b),restrict 1 (keyList false b)] R ∧
      (∀ seed ∈ ([] : List (Fin 2 × Occurrence)), R seed.1 seed.2) ↔ _
    constructor
    · intro h
      exact ⟨(restrict_exact 0 _ R).mp (h.1 _ List.mem_cons_self),
        (restrict_exact 1 _ R).mp (h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    · rintro ⟨a,b⟩
      refine ⟨?_,fun _ impossible => by cases impossible⟩
      intro c belongs
      rcases List.mem_cons.mp belongs with rfl | tail
      · exact (restrict_exact 0 _ R).mpr a
      · obtain rfl := List.mem_singleton.mp tail
        exact (restrict_exact 1 _ R).mpr b
  constructor
  · rintro ⟨p,h0,h1⟩
    have h := (semantics _).mp ((RowSchemeImage.image_exact (scheme b).rows _).mp ⟨p,rfl⟩)
    change CommonSignedChoiceSolver.instantiateRows (scheme b).rows p (0 : Fin 2) = A at h0
    change CommonSignedChoiceSolver.instantiateRows (scheme b).rows p (1 : Fin 2) = B at h1
    rwa [h0,h1] at h
  · intro both
    let R : Fin 2 → Row := Fin.cases A (fun _ => B)
    obtain ⟨p,yes⟩ := (RowSchemeImage.image_exact (scheme b).rows R).mpr ((semantics R).mpr both)
    refine ⟨p,?_,?_⟩
    · change CommonSignedChoiceSolver.instantiateRows (scheme b).rows p (0 : Fin 2) = A
      exact congrFun yes (0 : Fin 2)
    · change CommonSignedChoiceSolver.instantiateRows (scheme b).rows p (1 : Fin 2) = B
      exact congrFun yes (1 : Fin 2)

theorem sound (b : List Bool) (A B : Row) (h : pairImage (scheme b) 0 1 A B) : Disjoint A B := by
  rintro p ⟨a,c⟩
  obtain ⟨L,R⟩ := (pair_exact b A B).mp h
  have cap (s : Bool) (h : captured (keyList s b) p = true) : b[p.1]? = some s :=
    (keys_exact s b p.1).mp (List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp h).1))
  have l := cap true (L p a)
  have r := cap false (R p c)
  exact Bool.noConfusion (Option.some.inj (l.symm.trans r))

theorem complete (m : Nat) (A B : Row) (a : limited m A) (b : limited m B) (d : Disjoint A B) :
    ∃ sch ∈ (bits m).map scheme, pairImage sch 0 1 A B := by
  obtain ⟨s,ms,L,R⟩ := box_complete m A B a b d
  refine ⟨scheme s,List.mem_map.mpr ⟨s,ms,rfl⟩,(pair_exact s _ _).mpr ⟨?_,?_⟩⟩
  · intro p h
    obtain ⟨zero,row⟩ := L p h
    have k := (keys_exact true s p.1).mpr row
    simp [captured,zero,k]
  · intro p h
    obtain ⟨zero,row⟩ := R p h
    have k := (keys_exact false s p.1).mpr row
    simp [captured,zero,k]

def exactOn (m : Nat) (menu : List (Scheme 2)) : Prop :=
  ∀ A B, limited m A → limited m B → (Disjoint A B ↔ ∃ s ∈ menu, pairImage s 0 1 A B)

theorem optimal (m : Nat) :
    (∃ menu : List (Scheme 2), menu.length = 2^m ∧ exactOn m menu) ∧
      ∀ menu : List (Scheme 2), exactOn m menu → 2^m ≤ menu.length := by
  constructor
  · refine ⟨(bits m).map scheme,by rw [List.length_map,bits_length],?_⟩
    intro A B a b
    refine ⟨complete m A B a b,?_⟩
    rintro ⟨s,mem,holds⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact sound b A B holds
  · intro menu onScope
    let images := menu.map (fun s => pairImage s 0 1)
    have n := lower_bound m images ?_ ?_
    · simpa only [images,List.length_map] using n
    · intro rel relMem
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp relMem
      exact RowSchemeImage.pair_closed s 0 1
    · intro A B a b
      rw [onScope A B a b]
      constructor
      · rintro ⟨s,mem,h⟩
        exact ⟨_,List.mem_map.mpr ⟨s,mem,rfl⟩,h⟩
      · rintro ⟨rel,mem,h⟩
        obtain ⟨s,sm,rfl⟩ := List.mem_map.mp mem
        exact ⟨s,sm,h⟩


def fitsFiniteAtom (m : Nat) (menu : List (Scheme 2)) : Prop :=
  ∀ A B : Row, limited m A → limited m B →
    ((∃ v, CommonEffectPackedClauses.Models MinimalUnion.fixture (Fin.cases A (fun _ => B)) v) ↔
      ∃ s ∈ menu, pairImage s 0 1 A B)

theorem fits_exact (m : Nat) (menu : List (Scheme 2)) : fitsFiniteAtom m menu ↔ exactOn m menu := by
  have atom (A B : Row) :
      (∃ v, CommonEffectPackedClauses.Models MinimalUnion.fixture (Fin.cases A (fun _ => B)) v) ↔
      Disjoint A B :=
    MinimalUnion.models_exact (Fin.cases A (fun _ => B))
  exact ⟨fun h A B a b => (atom A B).symm.trans (h A B a b),
    fun h A B a b => (atom A B).trans (h A B a b)⟩

theorem atom_optimal (m : Nat) :
    (∃ menu : List (Scheme 2), menu.length = 2^m ∧ fitsFiniteAtom m menu) ∧
      ∀ menu : List (Scheme 2), fitsFiniteAtom m menu → 2^m ≤ menu.length := by
  have h := optimal m
  simpa only [fits_exact] using h

end Yulang.I143.C686.FiniteRowSchemes
