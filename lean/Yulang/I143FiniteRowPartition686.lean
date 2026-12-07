import Yulang.I143FreshKeyCopy686

/-! On m fixed zero-payload operation keys the optimal number of
union-closed alternatives is exactly 2^m.  Upper boxes live only in
this finite-scope statement, not in the production row-scheme syntax. -/
namespace Yulang.I143.C686.FiniteRowPartition
open Common (Row Occurrence rowLe rowJoin)
open DisjointRows (Disjoint point)
open RowJoinClosure (Relation JoinClosed)

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((bits n).map (false :: ·)) ++ ((bits n).map (true :: ·))

theorem bits_length (n : Nat) : (bits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bits,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem bits_exact (n : Nat) (b : List Bool) : b ∈ bits n ↔ b.length = n := by
  induction n generalizing b with
  | zero => simp [bits]
  | succ n ih =>
    cases b with
    | nil => simp [bits]
    | cons h t => cases h <;> simp [bits,ih]

private theorem map_nodup {α β : Type} (f : α → β) (ls : List α)
    (injective : ∀ a ∈ ls, ∀ b ∈ ls, f a = f b → a = b) (h : ls.Nodup) :
    (ls.map f).Nodup := by
  induction ls with
  | nil => simp
  | cons head tail ih =>
    have n := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (fun a ha b hb => injective a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) n.2⟩
    intro wrong
    obtain ⟨t,whereT,eq⟩ := List.mem_map.mp wrong
    exact n.1 ((injective t (List.mem_cons_of_mem _ whereT) head List.mem_cons_self eq) ▸ whereT)

theorem bits_nodup (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨map_nodup _ _ (fun a _ b _ h => (List.cons.inj h).2) ih,
      map_nodup _ _ (fun a _ b _ h => (List.cons.inj h).2) ih,?_⟩
    intro A hm B hn eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
    exact Bool.noConfusion (List.cons.inj eq).1

def sector (sign : Bool) (b : List Bool) : Row :=
  fun p => p.2 = [] ∧ b[p.1]? = some sign

def limited (m : Nat) (A : Row) : Prop :=
  ∀ p, A p → p.2 = [] ∧ p.1 < m

theorem sector_limited (s : Bool) (b : List Bool) : limited b.length (sector s b) := by
  rintro p ⟨zero,h⟩
  refine ⟨zero,?_⟩
  apply Classical.byContradiction
  intro no
  rw [List.getElem?_eq_none (Nat.le_of_not_gt no)] at h
  contradiction

theorem sector_disjoint (b : List Bool) : Disjoint (sector true b) (sector false b) :=
  fun _ h => by have neg := h.1.2.symm.trans h.2.2; contradiction

theorem limited_join (m : Nat) (A B : Row) (a : limited m A) (b : limited m B) :
    limited m (rowJoin A B) :=
  fun p h => h.elim (a p) (b p)

theorem same_branch (m : Nat) (branch : Relation) (closed : JoinClosed branch)
    (sound : ∀ A B, limited m A → limited m B → branch A B → Disjoint A B)
    (a b : List Bool) (ma : a ∈ bits m) (mb : b ∈ bits m)
    (ha : branch (sector true a) (sector false a)) (hb : branch (sector true b) (sector false b)) :
    a = b := by
  have la := (bits_exact m a).mp ma
  have lb := (bits_exact m b).mp mb
  have supported (s : Bool) (u : List Bool) (len : u.length = m) : limited m (sector s u) :=
    len ▸ sector_limited s u
  have no := sound _ _
    (limited_join _ _ _ (supported true a la) (supported true b lb))
    (limited_join _ _ _ (supported false a la) (supported false b lb))
    (closed _ _ _ _ ha hb)
  apply List.ext_getElem (la.trans lb.symm)
  intro i ia ib
  cases qa : a[i] <;> cases qb : b[i] <;> try rfl
  · exact False.elim (no (point i) ⟨Or.inr ⟨rfl,(List.getElem?_eq_getElem ib).trans (congrArg some qb)⟩,
      Or.inl ⟨rfl,(List.getElem?_eq_getElem ia).trans (congrArg some qa)⟩⟩)
  · exact False.elim (no (point i) ⟨Or.inl ⟨rfl,(List.getElem?_eq_getElem ia).trans (congrArg some qa)⟩,
      Or.inr ⟨rfl,(List.getElem?_eq_getElem ib).trans (congrArg some qb)⟩⟩)

theorem lower_bound (m : Nat) (menu : List Relation) 
    (closed : ∀ branch ∈ menu, JoinClosed branch)
    (exactOn : ∀ A B, limited m A → limited m B →
      (Disjoint A B ↔ ∃ branch ∈ menu, branch A B)) : 2^m ≤ menu.length := by
  classical
  let code (b : List Bool) := ∃ i : Fin menu.length, (menu.get i) (sector true b) (sector false b)
  have all (b : List Bool) (mem : b ∈ bits m) : code b := by
    have len := (bits_exact m b).mp mem
    obtain ⟨c,mc,h⟩ := (exactOn _ _ (len ▸ sector_limited true b) (len ▸ sector_limited false b)).mp
      (sector_disjoint b)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mc
    exact ⟨i,h⟩
  let pick (b : List Bool) : Nat :=
    if h : code b then (Classical.choose h).val else menu.length
  have keep (b : List Bool) (mem : b ∈ bits m) : pick b < menu.length := by
    unfold pick
    rw [dite_eq_left (all b mem)]
    exact (Classical.choose (all b mem)).isLt
  have injective (a : List Bool) (am : a ∈ bits m) (b : List Bool) (bm : b ∈ bits m)
      (eq : pick a = pick b) : a = b := by
    have j : Classical.choose (all a am) = Classical.choose (all b bm) := by
      apply Fin.ext
      simpa only [pick,dite_eq_left (all a am),dite_eq_left (all b bm)] using eq
    let i : Fin menu.length := Classical.choose (all a am)
    have mem := List.get_mem menu i
    refine same_branch m (menu.get i) (closed _ mem) (fun A B s t h => (exactOn A B s t).mpr ⟨_,mem,h⟩) a b am bm
      (Classical.choose_spec (all a am)) ?_
    unfold i
    rw [j]
    exact Classical.choose_spec (all b bm)
  have nd := map_nodup pick (bits m) injective (bits_nodup m)
  have incl : List.map pick (bits m) ⊆ List.range menu.length := by
    intro n seen
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp seen
    exact List.mem_range.mpr (keep b bm)
  have count := nd.length_le_of_subset incl
  simpa only [List.length_map,List.length_range,bits_length] using count

def box (b : List Bool) : Relation :=
  fun A B => rowLe A (sector true b) ∧ rowLe B (sector false b)

theorem box_closed (b : List Bool) : JoinClosed (box b) :=
  fun _ _ _ _ h k => ⟨fun p u => u.elim (h.1 p) (k.1 p),fun p u => u.elim (h.2 p) (k.2 p)⟩

theorem box_sound (b : List Bool) (A B : Row) (h : box b A B) : Disjoint A B :=
  fun p found => sector_disjoint b p ⟨h.1 p found.1,h.2 p found.2⟩

theorem box_complete (m : Nat) (A B : Row) (a : limited m A) (b : limited m B) (g : Disjoint A B) :
    ∃ mask ∈ bits m, box mask A B := by
  classical
  let mask : List Bool := List.ofFn (fun i : Fin m => decide (A (point i.val)))
  refine ⟨mask,(bits_exact m _).mpr List.length_ofFn,?_⟩
  have see (p : Occurrence) (short : p.1 < m) :
      mask[p.1]? = some (decide (A (point p.1))) := by
    have bound : p.1 < mask.length := by simpa [mask] using short
    rw [List.getElem?_eq_getElem bound]
    simp [mask,List.getElem_ofFn]
  constructor
  · intro p hp
    obtain ⟨zero,short⟩ := a p hp
    have eq : point p.1 = p := Prod.ext rfl zero.symm
    exact ⟨zero,(see p short).trans (congrArg some (decide_eq_true (eq ▸ hp)))⟩
  · intro p hp
    obtain ⟨zero,short⟩ := b p hp
    have eq : point p.1 = p := Prod.ext rfl zero.symm
    have no : ¬ A (point p.1) := fun h => g p ⟨eq ▸ h,hp⟩
    exact ⟨zero,(see p short).trans (congrArg some (decide_eq_false no))⟩

end Yulang.I143.C686.FiniteRowPartition
