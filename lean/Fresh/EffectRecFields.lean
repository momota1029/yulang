import Fresh.EffectRecBlock

/-! Reading a recursive answer by tag never chooses a single edge.
    A cursor is a finite union of states. Repeated projection does not
    unfold the underlying recursive answer. -/
namespace Fresh.Effect.Branch.Regular

namespace Fields
variable {N A : Type} [DecidableEq N]

def Read (g : Table N A) (xs : List N) (x : Data A) :=
  ∃ i ∈ xs, Path g i x

def links (g : Table N A) (xs : List N) : List (String × N) :=
  g.filterMap fun
    | (i,.edge t j) => if i ∈ xs then some (t,j) else none
    | _ => none

def names (g : Table N A) (xs) := Open.Ty.distinct ((links g xs).map Prod.fst)
def slot (g : Table N A) (xs t) :=
  ((links g xs).filter fun e => decide (e.1 = t)).map Prod.snd

theorem unique (g : Table N A) (xs) : (names g xs).Nodup := Open.Ty.unique _

theorem linked (g : Table N A) (xs t j) :
    (t,j) ∈ links g xs ↔ ∃ i ∈ xs, (i,.edge t j) ∈ g := by
  rw [links,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,h⟩,m,e⟩
    cases h with
    | edge =>
      by_cases a : i ∈ xs
      · simp only [a,ite_true] at e
        cases e; exact ⟨i,a,m⟩
      · simp [a] at e
    | _ => contradiction
  · rintro ⟨i,a,m⟩
    exact ⟨_,m,by simp [a]⟩

theorem member (g : Table N A) (xs t j) :
    j ∈ slot g xs t ↔ ∃ i ∈ xs, (i,.edge t j) ∈ g := by
  rw [slot,List.mem_map,← linked]
  constructor
  · rintro ⟨⟨u,k⟩,m,rfl⟩
    obtain ⟨b,e⟩ := List.mem_filter.mp m
    have h : u = t := of_decide_eq_true e
    subst u; exact b
  · exact fun b => ⟨_,List.mem_filter.mpr ⟨b,decide_eq_true rfl⟩,rfl⟩

theorem merged (g : Table N A) (xs t p) :
    Read g (slot g xs t) p ↔ Read g xs (.tag t p) := by
  constructor
  · rintro ⟨j,m,h⟩
    obtain ⟨i,a,b⟩ := (member ..).mp m
    exact ⟨i,a,.edge b h⟩
  · rintro ⟨i,a,h⟩
    cases h with
    | edge b k => exact ⟨_,(member ..).mpr ⟨i,a,b⟩,k⟩

theorem present [DecidableEq A] (rs : System N A) (xs t) :
    t ∈ names (solve rs) xs ↔ ∃ p, Read (solve rs) (slot (solve rs) xs t) p := by
  rw [names,Open.Ty.present,List.mem_map]
  constructor
  · rintro ⟨⟨u,j⟩,m,rfl⟩
    obtain ⟨i,a,b⟩ := (linked ..).mp m
    obtain ⟨_,d⟩ := productive b
    cases d with
    | edge _ h => exact ⟨_,j,(member ..).mpr ⟨i,a,b⟩,h⟩
  · rintro ⟨_,j,m,_⟩
    exact ⟨(t,j),(linked ..).mpr ((member ..).mp m),rfl⟩

theorem all [DecidableEq A] {Q} [DecidableEq Q] (rs : System N A) (xs t)
    (m : Demand A Q) (q) :
    (slot (solve rs) xs t).all (fun i => m.check (solve rs) i q) = true ↔
      ∀ x, Read (solve rs) xs (.tag t x) → m.Allows q x := by
  rw [List.all_eq_true]
  constructor
  · intro yes x h
    obtain ⟨i,a,b⟩ := (merged ..).mpr h
    exact (m.check_exact ..).mp (yes i a) x b
  · exact fun yes i a => (m.check_exact ..).mpr fun x b => yes x ((merged ..).mp ⟨i,a,b⟩)

end Fields
end Fresh.Effect.Branch.Regular
