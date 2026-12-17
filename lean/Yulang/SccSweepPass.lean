import Yulang.SccSweepState

/-! A single pass in dependency order. Each step writes one adjacency
list and one root and activity bit per member. All earlier decisions
remain true without reprocessing a successor. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

variable {g : Graph} {s : State} {done : Nat → Prop} {a : Group} {r : Result}
    {ss : List Nat} {i j k b : Nat}

def mask (g : Graph) (ss : List Nat) := mark (Array.replicate g.size false) ss true

structure Plan (g : Graph) (ss : List Nat) (done : Nat → Prop) (s : State)
    (a : Group) (r : Result) : Prop where
  target : r.root = a.leader ∨ done r.root
  seeded : flag (mask g ss) a = true → r.root = a.leader ∧ r.live = true
  empty : r.live = false → r.root = a.leader ∧ r.edges = []
  retained : r.root = a.leader → r.edges = exits g s a
  alias : r.root ≠ a.leader → ∀ b, b ∈ exits g s a ↔ r.root = b
  stored : ∀ j ∈ r.edges, r.root = a.leader ∧ done j

namespace Correct

theorem plan (h : Correct g ss done s) (ok : Next g done a) :
    Plan g ss done s a (choose a.leader (flag (mask g ss) a) (exits g s a)) := by
  suffices ∀ r, Decision a.leader (flag (mask g ss) a) (exits g s a) r →
      Plan g ss done s a r from this _ (choose_spec ..)
  intro r d
  cases d with
  | empty off none =>
    exact ⟨.inl rfl, by simp [off], by simp, fun _ => none.symm, by simp, by simp⟩
  | alias off only =>
    rename_i root
    have earlier := h.destination ((only root).mpr rfl)
    have ne : root ≠ a.leader := fun eq => ok.fresh (eq ▸ earlier)
    exact ⟨.inr earlier, by simp [off], by simp, fun eq => (ne eq).elim,
      fun _ => only, by simp⟩
  | keep =>
    exact ⟨.inl rfl, by simp, by simp, fun _ => rfl, by simp, fun _ mem => ⟨rfl, h.destination mem⟩⟩

private theorem leader_iff (h : Correct g ss done s) (ok : Next g done a)
    (p : Plan g ss done s a r) (mem : i ∈ a.members) :
    Mutual g i r.root ↔ r.root = a.leader := by
  constructor
  · intro same
    exact p.target.resolve_right (h.fresh ok
      ((ok.exact _).mpr (((ok.exact i).mp mem).trans same)))
  · intro eq
    rw [eq]
    exact ((ok.exact i).mp mem).symm

theorem progress (h : Correct g ss done s) (valid : Bounded g) (ok : Next g done a)
    (p : Plan g ss done s a r) : Correct g ss (extend done a) (s.install a r) := by
  have lead := (ok.exact _).mpr (Mutual.refl g a.leader)
  have old := fun {i} (prev : done i) => h.unchanged ok r prev
  have new := fun {i} (mem : i ∈ a.members) => h.hit valid ok r mem
  constructor
  · exact (mark_spec ..).1.trans h.roots
  · exact (mark_spec ..).1.trans h.active
  · exact Array.size_setIfInBounds.trans h.out
  · rintro i (prev | here)
    · exact h.bounded _ prev
    · exact ((ok.exact i).mp here).1.lt valid ok.bound
  · rintro i (prev | here) j edge
    · exact .inl (h.closed _ prev _ edge)
    · by_cases mem : j ∈ a.members
      · exact .inr mem
      · exact .inl (ok.dependencies _ here _ edge mem)
  · intro i live
    by_cases mem : i ∈ a.members
    · exact .inr mem
    · change (mark s.active a.members r.live)[i]?.getD false = true at live
      rw [(mark_spec ..).2, ite_eq_right (fun hit => mem hit.1)] at live
      exact .inl (h.present i live)
  · rintro i (prev | here)
    · rw [(old prev).1]
      exact .inl (h.located i prev)
    · rw [(new here).1]
      rcases p.target with eq | prev
      · rw [eq]; exact .inr lead
      · exact .inl prev
  · rintro i (prev | here) j same
    · have prev' := h.along prev same.1
      rw [(old prev).1, (old prev').1, (old prev).2.1, (old prev').2.1]
      exact h.constant i prev j same
    · have mem := (ok.exact j).mpr (((ok.exact i).mp here).trans same)
      rw [(new here).1, (new mem).1, (new here).2, (new mem).2]
      exact ⟨rfl, rfl⟩
  · rintro i (prev | here) seed
    · rw [(old prev).1, (old prev).2.1]
      exact h.seed i prev seed
    · rw [(new here).1, (new here).2, h.leader_iff ok p here]
      exact p.seeded ((seeded valid ok).mpr ⟨i, here, seed⟩)
  · rintro i (prev | here) inactive
    · rw [(old prev).2.1] at inactive
      rw [(old prev).1, (old (h.located i prev)).2.2]
      exact h.empty i prev inactive
    · rw [(new here).2] at inactive
      obtain ⟨eq, none⟩ := p.empty inactive
      rw [(new here).1, eq, h.written ok, none]
      exact ⟨((ok.exact i).mp here).symm, rfl⟩
  · rintro i (prev | here) same b
    · rw [(old prev).1] at same
      rw [(old prev).1, (old (h.located i prev)).2.2, h.keep_leaves ok r prev]
      exact h.retained i prev same b
    · rw [(new here).1, h.leader_iff ok p here] at same
      rw [(new here).1, same, h.written ok, p.retained same, h.new_leaves ok r here]
  · rintro i (prev | here) different b
    · rw [(old prev).1] at different
      rw [(old prev).1, h.keep_leaves ok r prev]
      exact h.alias i prev different b
    · rw [(new here).1, h.leader_iff ok p here] at different
      rw [(new here).1, h.new_leaves ok r here]
      exact p.alias different b
  · intro i j edge
    by_cases eq : a.leader = i
    · subst i
      rw [h.written ok] at edge
      obtain ⟨fixed, prev⟩ := p.stored j edge
      exact ⟨.inr lead, (new lead).1.trans fixed, .inl prev⟩
    · have prior : j ∈ next s.out i := by simpa [State.install, next, eq] using edge
      obtain ⟨prev, fixed, earlier⟩ := h.stored i j prior
      exact ⟨.inl prev, (old prev).1.trans fixed, .inl earlier⟩

theorem process {groups : List Group} (valid : Bounded g) (schedule : Schedule g done groups)
    (h : Correct g ss done s) :
    ∃ final, Correct g ss final (groups.foldl (step g (mask g ss)) s) ∧
      ∀ i, i < g.size → final i := by
  induction schedule generalizing s with
  | complete all => exact ⟨_, h, all⟩
  | more ok _ ih => exact ih (h.progress valid ok (h.plan ok))

end Correct

end Yulang.UnifiedInference.SccProjection.Sweep
