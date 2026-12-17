import Yulang.SccSweepCorrect
import Yulang.SccLocalWork

/-! Linear work of the dependency-ordered sweep. Costs count table and
list visits, not bytes, reference-counting behavior, or comparisons used
for an optional sorting pass. This excludes the two DFSs which supply
the schedule. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

variable {g : Graph} {s : State} {done : Nat → Prop} {a : Group} {r : Result}
    {ss : List Nat} {i j k b : Nat}

open Local (arcCount)
variable {as : List Group}

theorem visits (valid : Bounded g) (order : Schedule g done as) (h : Correct g ss done s) :
    (as.flatMap Group.members).Nodup ∧
    ∀ i, i ∈ as.flatMap Group.members ↔ ¬ done i ∧ i < g.size := by
  induction order generalizing s with
  | complete all =>
    exact ⟨List.nodup_nil, fun i => ⟨by simp, fun p => (p.1 (all _ p.2)).elim⟩⟩
  | @more prev rest a ok _ ih =>
    obtain ⟨once, covered⟩ := ih (h.progress valid ok (h.plan ok))
    rw [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨ok.once, once, ?_⟩, ?_⟩
    · intro i mem j later eq
      subst j
      exact ((covered i).mp later).1 (.inr mem)
    · intro i
      rw [List.mem_append, covered]
      constructor
      · rintro (here | ⟨later, lt⟩)
        · exact ⟨h.fresh ok here, ((ok.exact i).mp here).1.lt valid ok.bound⟩
        · exact ⟨fun before => later (.inl before), lt⟩
      · rintro ⟨notYet, lt⟩
        by_cases here : i ∈ a.members
        · exact .inl here
        · exact .inr ⟨fun prev => prev.elim notYet here, lt⟩

theorem perm (valid : Bounded g) (order : Schedule g (fun _ => False) as) :
    (as.flatMap Group.members).Perm (List.range g.size) := by
  obtain ⟨once, covered⟩ := visits valid order (start g [])
  exact (List.perm_ext_iff_of_nodup once List.nodup_range).mpr fun i => by
    rw [covered, List.mem_range]
    simp

/-- Read each predecessor list once to collect exits. -/
theorem scan_once (valid : Bounded g) (order : Schedule g (fun _ => False) as) :
    ((as.flatMap Group.members).flatMap (next g)).length = arcCount g := by
  rw [(List.Perm.flatMap_right (next g) (perm valid order)).length_eq,
    ← Local.edge_count, Components.edges]
  simp only [List.length_flatMap, List.length_map]

private theorem exits_le (g : Graph) (s : State) (a : Group) :
    (exits g s a).length ≤ (a.members.flatMap (next g)).length := by
  unfold exits
  induction a.members with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (List.length_filterMap_le ..) ih

/-- One write to the output row per group. Members are scanned for
the seed flag and the exits, then to publish roots and activity bits.
Each adjacency is read once, and at most one comparison per surviving
exit checks for a redirect. Charge full traversals even on early exit. -/
def cost (g : Graph) (m : Array Bool) (s : State) : List Group → Nat
  | [] => 0
  | a :: rest =>
    1 + 4 * a.members.length + (a.members.flatMap (next g)).length +
      (exits g s a).length + cost g m (step g m s a) rest

private theorem charge (s : State) (m : Array Bool) (order : Schedule g done as) :
    cost g m s as ≤ 5 * (as.flatMap Group.members).length +
      2 * ((as.flatMap Group.members).flatMap (next g)).length := by
  induction order generalizing s with
  | complete => simp [cost]
  | @more prev rest a ok _ ih =>
    have count := List.length_pos_of_mem ((ok.exact _).mpr (Mutual.refl g _))
    have bound := exits_le g s a
    have later := ih (step g m s a)
    simp only [cost, List.flatMap_cons, List.length_append, List.flatMap_append]
    omega

/-- Four initial tables of size V and one seed-mask write per seed.
There is no term for the number of projected queries or paths. -/
def work (g : Graph) (ss : List Nat) (as : List Group) :=
  4 * g.size + ss.length + cost g (mask g ss) (initial g.size) as

theorem linear (valid : Bounded g) (order : Schedule g (fun _ => False) as) (ss : List Nat) :
    work g ss as ≤ 9 * g.size + ss.length + 2 * arcCount g := by
  have bound := charge (initial g.size) (mask g ss) order
  rw [(perm valid order).length_eq, List.length_range, scan_once valid order] at bound
  unfold work
  omega

end Yulang.UnifiedInference.SccProjection.Sweep
