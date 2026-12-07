import Yulang.I143CountableRows686

/-! Fresh operation keys of the existing finite row graphs have the same
transport rules. Copying one fresh fibre to another preserves all models. -/
namespace Yulang.I143.C686.FreshKeyCopy
open Common (Occurrence Row rowJoin)
open CommonSignedFlowFamily (Action captured)
open CommonSignedChoiceSolver (Problem)
open CommonSignedUnionCompilation (Scheme)
open CommonEffectRequestGeneration (Permission)
open C681.AdaptiveTags (next below_next)
open SchemeKeyBoundary (keys)
open DisjointRows (Disjoint point)
open CountableRows (along apart)

def actionKeys : Action → List Nat
  | .identity | .shift _ .all _ => []
  | .shift _ (.only ks) _ | .residual ks => ks

def used (p : Problem n) : List Nat := keys p ++ p.clauses.flatMap (fun c => actionKeys c.action)

def remap (f : Nat → Nat) (o : Occurrence) : Occurrence := (f o.1,o.2)

theorem transport (a : Action) (f : Nat → Nat)
    (keeps : ∀ k, (f k ∈ actionKeys a) ↔ k ∈ actionKeys a)
    (u v : Occurrence) (h : a.run u = some v) :
    a.run (remap f u) = some (remap f v) := by
  cases a with
  | identity => exact congrArg (Option.map (remap f)) h
  | shift i p delta =>
    obtain rfl := Option.some.inj h
    have allowed : p.allows (f u.1) = p.allows u.1 := by
      cases p with
      | all => rfl
      | only ks =>
        have m := keeps u.1
        simp only [actionKeys] at m
        simp only [Permission.allows,List.contains_eq_mem]
        simp only [m]
    change some (f u.1, u.2.mapIdx fun c w =>
      if c = i ∧ p.allows (f u.1) = false then w + delta else w) =
      some (f u.1, u.2.mapIdx fun c w =>
        if c = i ∧ p.allows u.1 = false then w + delta else w)
    rw [allowed]
  | residual ks =>
    have member := keeps u.1
    simp only [actionKeys] at member
    have eq : captured ks (remap f u) = captured ks u := by
      unfold captured
      change (ks.contains (f u.1) && _) = (ks.contains u.1 && _)
      simp only [List.contains_eq_mem,member,remap]
    simp only [Action.run,eq]
    simp only [Action.run] at h
    split at h
    · contradiction
    · rename_i no
      simp only [no]
      exact congrArg (Option.map (remap f)) h

def copy (a b k : Nat) : Nat := if k = a then b else k

theorem model_copy (p : Problem n) (a b : Nat) (ha : a ∉ used p) (hb : b ∉ used p)
    (R : Fin n → Row) (h : p.Models R) :
    p.Models (fun i o => R i (remap (copy a b) o)) := by
  refine ⟨?_,?_⟩
  · intro c m source target present run
    have adapted := transport c.action (copy a b) (fun k => ?_) source target run
    · exact h.1 c m _ _ present adapted
    · by_cases eq : k = a
      · subst k
        simp only [copy]
        have inclusion (t : Nat) (x : t ∈ actionKeys c.action) : t ∈ used p :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,x⟩)
        exact ⟨fun x => False.elim (hb (inclusion b x)),fun x => False.elim (ha (inclusion a x))⟩
      · simp [copy,eq]
  · intro s m
    have old : s.2.1 ∈ used p := List.mem_append_left _ (List.mem_map.mpr ⟨s,m,rfl⟩)
    have different : s.2.1 ≠ a := fun same => ha (same ▸ old)
    change R s.1 (copy a b s.2.1,s.2.2)
    simpa only [copy,ite_eq_right different,Prod.eta] using h.2 s m

theorem pair_copies (p : Scheme n) (i j : Fin n) (A B : Row)
    (a b : Nat) (ha : a ∉ used (RowSchemeImage.active p.rows))
    (hb : b ∉ used (RowSchemeImage.active p.rows))
    (member : RowSchemeImage.pairImage p i j A B) :
    RowSchemeImage.pairImage p i j (A ∘ remap (copy a b)) (B ∘ remap (copy a b)) := by
  obtain ⟨q,L,R⟩ := member
  have model := (RowSchemeImage.image_exact p.rows _).mp ⟨q,rfl⟩
  obtain ⟨v,e⟩ := (RowSchemeImage.image_exact p.rows _).mpr
    (model_copy (RowSchemeImage.active p.rows) a b ha hb _ model)
  refine ⟨v,?_,?_⟩
  · change CommonSignedChoiceSolver.instantiateRows p.rows v (p.input i) = _
    rw [e,← L]
    rfl
  · change CommonSignedChoiceSolver.instantiateRows p.rows v (p.input j) = _
    rw [e,← R]
    rfl

def even (k : Nat) : Prop := k % 2 = 0

theorem no_safe_branch (p : Scheme n) (i j : Fin n)
    (safe : ∀ A B, RowSchemeImage.pairImage p i j A B → Disjoint A B) :
    ¬ RowSchemeImage.pairImage p i j (along even) (apart even) := by
  intro hit
  let usedKeys := used (RowSchemeImage.active p.rows)
  let a := 2 * next usedKeys
  let b := a + 1
  have ha : a ∉ usedKeys := fun h => by
    have lt := below_next usedKeys a h
    dsimp [a] at lt
    omega
  have hb : b ∉ usedKeys := fun h => by
    have lt := below_next usedKeys b h
    dsimp [b,a] at lt
    omega
  have hitCopy := pair_copies p i j _ _ a b ha hb hit
  have union := RowSchemeImage.pair_closed p i j _ _ _ _ hit hitCopy
  have ae : even a := by
    dsimp [even,a]
    omega
  have bo : ¬ even b := by
    dsimp [even,b,a]
    omega
  have copyHit : (apart even ∘ remap (copy a b)) (point a) := by
    simpa [Function.comp_def,remap,copy,point,apart] using bo
  exact safe _ _ union (point a) ⟨Or.inl ⟨rfl,ae⟩,Or.inr copyHit⟩

theorem no_arbitrary_cover {ι : Type} (menu : ι → Scheme n) (i j : Fin n) :
    ¬ ∀ A B, Disjoint A B ↔ ∃ k, RowSchemeImage.pairImage (menu k) i j A B := by
  intro fit
  obtain ⟨k,hit⟩ := (fit _ _).mp (CountableRows.diagonal_disjoint even)
  exact no_safe_branch (menu k) i j (fun A B exactHit => (fit A B).mpr ⟨k,exactHit⟩) hit

theorem actual_atom_not_arbitrary {ι : Type} (menu : ι → Scheme 2) :
    ¬ ∀ A B : Row,
      (∃ v, CommonEffectPackedClauses.Models MinimalUnion.fixture (Fin.cases A (fun _ => B)) v) ↔
      ∃ k, RowSchemeImage.pairImage (menu k) 0 1 A B := by
  intro h
  apply no_arbitrary_cover menu 0 1
  intro A B
  exact (MinimalUnion.models_exact (Fin.cases A (fun _ => B))).symm.trans (h A B)

end Yulang.I143.C686.FreshKeyCopy
