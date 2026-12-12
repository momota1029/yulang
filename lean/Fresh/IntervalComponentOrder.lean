import Fresh.IntervalComponentBuild

/-!
Process declarations in increasing reachability rank. A frame contains
all the members of one SCC. The cache is newest first. Only a miss
can start a component, and every external callee is already in cache.
-/
namespace Fresh.Interval.Scc.Program
open LetPoly (Formula Offers)

def run (p : Program) : List Nat → Cache → Cache
  | [], cache => cache
  | i :: rest, cache =>
    if (fetch cache i).isSome then p.run rest cache
    else p.run rest (p.frame i cache :: cache)

def schedule (p : Program) := p.run p.order []

def Available (p : Program) (cache : Cache) (i : Nat) :=
  ∀ c ∈ p.calls, c.caller ∈ p.members i → c.target ∉ p.members i →
    (fetch cache c.target).isSome = true

inductive Built (p : Program) : Cache → Prop where
  | nil : Built p []
  | push {cache i} : Built p cache → i ∈ p.names → fetch cache i = none →
      p.Available cache i → Built p (p.frame i cache :: cache)

variable {p : Program} {cache : Cache} {i j : Nat}

theorem Built.exact (h : p.Built cache) (ok : p.Closed)
    (hit : (fetch cache i).isSome = true) : p.Exact cache i := by
  induction h generalizing i with
  | nil => contradiction
  | @push old root _ _ _ ready ih =>
    by_cases mem : i ∈ p.members root
    · exact frame_exact ok (fun c e src out => ih (ready c e src out)) mem
    · have eq : fetch (p.frame root old :: old) i = fetch old i := by
        simp [fetch,frame,mem]
      rw [eq] at hit
      intro n lt ρ t
      unfold read
      rw [eq]
      exact ih hit n lt ρ t

theorem Built.whole (h : p.Built cache) {f} (e : f ∈ cache) (m : i ∈ f.ids) :
    f.ids = p.members i ∧ i ∈ p.names := by
  induction h with
  | nil => contradiction
  | @push old root _ _ _ _ ih =>
    rcases List.mem_cons.mp e with rfl | e
    · change i ∈ p.members root at m
      exact ⟨(same_members m).symm,((members_exact _ _ _).mp m).1⟩
    · exact ih e

private theorem found (cache : Cache) (i) :
    (fetch cache i).isSome = true ↔ ∃ f ∈ cache, i ∈ f.ids := by
  induction cache with
  | nil => simp [fetch]
  | cons f fs ih =>
    by_cases h : i ∈ f.ids <;> simp [fetch,h,ih]

theorem Built.once (h : p.Built cache) (i) :
    (cache.filter (fun f => decide (i ∈ f.ids))).length =
      if (fetch cache i).isSome then 1 else 0 := by
  induction h with
  | nil => rfl
  | @push old root built dec miss _ ih =>
    by_cases mem : i ∈ p.members root
    · have absent : fetch old i = none := by
        cases hi : fetch old i with
        | none => rfl
        | some q =>
          obtain ⟨f,e,m⟩ := (found old i).mp (by simp [hi])
          have hit := (found old root).mpr ⟨f,e,by
            rw [(built.whole e m).1,same_members mem]; exact self dec⟩
          rw [miss] at hit; contradiction
      simp [fetch,frame,mem,ih,absent]
    · simp [fetch,frame,mem,ih]

private theorem complete (ok : p.Closed) (xs : List Nat)
    (dec : ∀ i ∈ xs, i ∈ p.names)
    (sorted : xs.Pairwise (fun i j => p.rank i ≤ p.rank j))
    (built : p.Built cache)
    (covered : ∀ j ∈ p.names, j ∉ xs → (fetch cache j).isSome = true) :
    p.Built (p.run xs cache) ∧ ∀ j ∈ p.names, (fetch (p.run xs cache) j).isSome = true := by
  induction xs generalizing cache with
  | nil => exact ⟨built,fun j m => covered j m (by simp)⟩
  | cons i xs ih =>
    obtain ⟨di,ds⟩ := List.forall_mem_cons.mp dec
    obtain ⟨low,sorted⟩ := List.pairwise_cons.mp sorted
    have prev (j) (m : j ∈ p.names) (absent : j ∉ xs) (ne : j ≠ i) :=
      covered j m (fun h => (List.mem_cons.mp h).elim ne absent)
    rw [run]
    cases hit : fetch cache i with
    | some q =>
      apply ih ds sorted built
      intro j m absent
      by_cases eq : j = i
      · subst j; simp [hit]
      · exact prev j m absent eq
    | none =>
      have avail : p.Available cache i := by
        intro c mem src out
        have lt := earlier ok di mem src out
        exact prev _ (ok c mem).2 (fun m => Nat.not_le_of_lt lt (low _ m))
          (fun eq => Nat.lt_irrefl _ (eq ▸ lt))
      apply ih ds sorted (.push built di hit avail)
      intro j m absent
      by_cases mem : j ∈ p.members i
      · simp [fetch,frame,mem]
      · have ne : j ≠ i := by rintro rfl; exact mem (self di)
        simpa [fetch,frame,mem] using prev j m absent ne

theorem scheduled (ok : p.Closed) :
    p.Built p.schedule ∧ ∀ i ∈ p.names, (fetch p.schedule i).isSome = true :=
  complete ok p.order (by simp [order]) p.ordered .nil
    (fun _ m no => False.elim (no (by simpa [order] using m)))

theorem schedule_once (ok : p.Closed) (dec : i ∈ p.names) :
    (p.schedule.filter (fun f => decide (i ∈ f.ids))).length = 1 := by
  rw [(scheduled ok).1.once,(scheduled ok).2 i dec,ite_eq_left rfl]

theorem read_exact (ok : p.Closed) (i ρ t) :
    Offers (p.read p.schedule i) p.variance ρ t ↔ p.Instance i ρ t := by
  obtain ⟨built,covered⟩ := scheduled ok
  cases h : fetch p.schedule i with
  | some q => exact exact_instance (built.exact ok (by simp [h])) _ _
  | none =>
    simp only [read,h]
    exact ⟨fun o => False.elim (LetPoly.reject_exact _ _ o),fun a => by
      have hit := covered i (declared a)
      rw [h] at hit; contradiction⟩

end Fresh.Interval.Scc.Program
