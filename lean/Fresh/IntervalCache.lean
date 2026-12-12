import Fresh.IntervalComponentLet

/-!
The table for a component is independent of the order of unrelated
frames. Equality here is syntactic: later probes can inspect bounds,
rather than just asking for an instance at a fixed type.
-/
namespace Fresh.Interval.Scc

def Known (cache : Cache) (i : Nat) := (fetch cache i).isSome = true

theorem known_cons (f cache i) : Known (f :: cache) i ↔ i ∈ f.ids ∨ Known cache i := by
  by_cases m : i ∈ f.ids <;> simp [Known,fetch,m]

namespace Program

variable {p : Program} {a b : Cache} {i j : Nat} {q : LetPoly.Formula}

theorem Built.origin (built : p.Built a) (hit : fetch a i = some q) :
    ∃ prev, p.Built prev ∧ p.Available prev i ∧ q = (p.frame i prev).table := by
  induction built with
  | nil => contradiction
  | @push old root prior _ _ avail ih =>
    by_cases mem : i ∈ p.members root
    · have eq := same_members mem
      refine ⟨old,prior,by unfold Available; rw [eq]; exact avail,?_⟩
      simp only [fetch,frame,mem,↓reduceIte,Option.some.injEq] at hit
      simp only [frame,eq,hit]
    · exact ih (by simpa [fetch,frame,mem] using hit)

private theorem frame_congr (ha : p.Available a i) (hb : p.Available b i)
    (agree : ∀ j, Known a j → Known b j → fetch a j = fetch b j) :
    p.frame i a = p.frame i b := by
  have calls : p.build (p.members i) a = p.build (p.members i) b := by
    unfold build
    dsimp only
    congr 2
    apply List.map_congr_left
    intro c mem
    obtain ⟨e,src⟩ := List.mem_filter.mp mem
    by_cases localCall : c.target ∈ p.members i
    · simp only [call,localCall,↓reduceIte]
    · have known := of_decide_eq_true src
      have same := agree _ (ha c e known localCall) (hb c e known localCall)
      simp only [call,localCall,↓reduceIte,read,same]
  simp only [frame,calls]

theorem Built.unique (ha : p.Built a) (hb : p.Built b)
    (ka : Known a i) (kb : Known b i) : fetch a i = fetch b i := by
  induction ha generalizing i b with
  | nil => contradiction
  | @push old root _ _ _ avail ih =>
    by_cases mem : i ∈ p.members root
    · obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp kb
      obtain ⟨prev,built,ready,rfl⟩ := hb.origin hr
      have atRoot : p.Available old i := by unfold Available; rw [same_members mem]; exact avail
      have eq := frame_congr atRoot ready (fun _ x y => ih built x y)
      rw [hr,← eq]
      simp [fetch,frame,mem,same_members mem]
    · simp only [Known,fetch,frame,mem,↓reduceIte] at ka ⊢
      exact ih hb ka kb

theorem Built.declared (built : p.Built a) (hit : Known a i) : i ∈ p.names := by
  induction built with
  | nil => contradiction
  | push _ _ _ _ ih =>
    rcases (known_cons _ _ _).mp hit with m | known
    · exact ((members_exact _ _ _).mp m).1
    · exact ih known

theorem Built.edge (built : p.Built a) (hit : Known a i) (e : (i,j) ∈ p.graph) :
    Known a j := by
  induction built with
  | nil => contradiction
  | @push old root _ _ _ avail ih =>
    apply (known_cons _ _ _).mpr
    rcases (known_cons _ _ _).mp hit with mem | known
    · obtain ⟨c,h,eq⟩ := List.mem_map.mp e
      cases eq
      by_cases dst : c.target ∈ p.members root
      · exact .inl dst
      · exact .inr (avail c h mem dst)
    · exact .inr (ih known)

theorem Built.canonical (ok : p.Closed) (built : p.Built a) (hit : Known a i) :
    fetch a i = fetch p.schedule i :=
  built.unique (scheduled ok).1 hit ((scheduled ok).2 i (built.declared hit))

end Program
end Fresh.Interval.Scc
