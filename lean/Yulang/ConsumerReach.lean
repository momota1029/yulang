import Yulang.FormalRoutes

/-!
Nearest consumers in the second half of Boundary::correlate. The original
rows are indexed by destination. Both relay tables point forward. Sites,
consumer keys and tail keys come from the preceding selection of calls.
-/
namespace Yulang.ConsumerReach

open BoundaryCut (Rows row)
open SchemeRow (Edge Path)
open FormalRoutes (Segment)
open ReachCertificate (Reaches)

/-- The optimization for at most one consumer applies even at a different
site which was not classified as a consumer. -/
def cuts (consumers : List Nat) : List Nat :=
  if consumers.length > 1 then consumers else []

def stop (rows : Rows) (stops : List Nat) (site i : Nat) : List Nat :=
  if i != site && stops.contains i then [] else row rows i

private def links (sources sites : List Nat) (visits actual : Rows) (relay : Bool) : Bool :=
  decide (actual.map Prod.fst).Nodup &&
  actual.all (fun r => sources.contains r.1 && !r.2.isEmpty) &&
  sources.all fun i =>
    decide ((row actual i).Perm
      (sites.filter fun j => (!relay || i != j) && (row visits j).contains i))

/-- One complete search per site, including sites without direct inputs.
Both sparse output tables omit empty rows. -/
def check (consumers sites tails : List Nat) (rows visits starts next : Rows) : Bool :=
  decide consumers.Nodup && decide sites.Nodup && decide tails.Nodup &&
  consumers.all sites.contains && decide ((visits.map Prod.fst).Perm sites) &&
  sites.all (fun j => ReachCertificate.check (stop rows (cuts consumers) j) [j] (row visits j)) &&
  links tails sites visits starts false && links (cuts consumers) sites visits next true

def checkReached (starts next : Rows) (src : Nat) (order reached : List Nat) : Bool :=
  ReachCertificate.check (row next) (row starts src) order && decide (reached.Perm order)

def checkLive (starts next : Rows) (order live : List Nat) : Bool :=
  ReachCertificate.check (row next) (starts.flatMap Prod.snd) order && decide (live.Perm order)

variable {consumers sites tails stops : List Nat} {rows visits starts next : Rows}
    {i j k src dst : Nat} {order reached live : List Nat}

private theorem stop_iff :
    Reaches (stop rows stops j) [j] i ↔ i = j ∨ Segment rows stops i j := by
  constructor
  · intro r
    induction r with
    | seed h => exact .inl (List.mem_singleton.mp h)
    | @step k i _ e ih =>
      by_cases eq : k = j
      · subst k
        exact .inr (.edge (by simpa [stop, Edge] using e))
      · have outside : k ∉ stops := fun mem => by simp [stop, eq, mem] at e
        exact .inr (.step (by simpa [stop, Edge, outside] using e) outside (ih.resolve_left eq))
  · rintro (rfl | seg)
    · exact .seed (by simp)
    · induction seg with
      | @edge i j e => exact .step (i := j) (.seed (by simp)) (by simpa [stop, Edge] using e)
      | step e out _ ih => exact .step ih (by simpa [stop, out, Edge] using e)

private theorem row_iff {table : Rows} (nd : (table.map Prod.fst).Nodup) :
    j ∈ row table i ↔ ∃ js, (i, js) ∈ table ∧ j ∈ js := by
  unfold row
  constructor
  · intro mem
    cases found : table.lookup i with
    | none => simp [found] at mem
    | some js =>
      obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp found
      exact ⟨js, List.mem_iff_append.mpr ⟨pre, post, eq⟩, by simpa [found] using mem⟩
  · rintro ⟨js, entry, mem⟩
    obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp entry
    rw [eq, List.map_append, List.map_cons, List.nodup_append] at nd
    have found : table.lookup i = some js := by
      refine List.lookup_eq_some_iff.mpr ⟨pre, post, eq, ?_⟩
      intro c hc
      apply bne_iff_ne.mpr
      intro same
      exact nd.2.2 i (List.mem_map.mpr ⟨c, hc, same.symm⟩) i (by simp) rfl
    simpa [found] using mem

private theorem links_iff {sources : List Nat} {actual : Rows} {relay : Bool}
    (h : links sources sites visits actual relay = true) :
    j ∈ row actual i ↔
      i ∈ sources ∧ j ∈ sites ∧ (relay = false ∨ i ≠ j) ∧ i ∈ row visits j := by
  simp only [links, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  by_cases hi : i ∈ sources
  · rw [(h.2 i hi).mem_iff]
    simp [hi]
  · refine iff_of_false (fun mem => ?_) (fun r => hi r.1)
    obtain ⟨js, entry, _⟩ := (row_iff h.1.1).mp mem
    exact hi (h.1.2 (i, js) entry).1

theorem visits_iff (h : check consumers sites tails rows visits starts next = true)
    (site : j ∈ sites) (i : Nat) :
    i ∈ row visits j ↔ i = j ∨ Segment rows (cuts consumers) i j := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  exact (ReachCertificate.exact_of_check (h.1.1.2 j site) i).trans stop_iff

theorem starts_visit_iff (h : check consumers sites tails rows visits starts next = true)
    (i j : Nat) :
    j ∈ row starts i ↔ i ∈ tails ∧ j ∈ sites ∧ i ∈ row visits j := by
  simp only [check, Bool.and_eq_true_iff] at h
  simp only [links_iff h.1.2, true_or, true_and]

theorem starts_iff (h : check consumers sites tails rows visits starts next = true)
    (i j : Nat) :
    j ∈ row starts i ↔ i ∈ tails ∧ j ∈ sites ∧ (i = j ∨ Segment rows (cuts consumers) i j) := by
  rw [starts_visit_iff h]
  exact and_congr_right fun _ => and_congr_right fun site => visits_iff h site i

theorem next_iff (h : check consumers sites tails rows visits starts next = true)
    (i j : Nat) :
    j ∈ row next i ↔ i ∈ cuts consumers ∧ j ∈ sites ∧ i ≠ j ∧
      Segment rows (cuts consumers) i j := by
  have trace := visits_iff h (j := j)
  rw [links_iff (Bool.and_eq_true_iff.mp h).2]
  simp only [Bool.true_eq_false, false_or]
  refine and_congr_right fun _ => and_congr_right fun site => and_congr_right fun ne => ?_
  exact (trace site i).trans (or_iff_right ne)

theorem consumer_site (h : check consumers sites tails rows visits starts next = true)
    (member : i ∈ consumers) : i ∈ sites := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at h
  exact h.1.1.1.1.2 i member

theorem cut_site (h : check consumers sites tails rows visits starts next = true)
    (cut : i ∈ cuts consumers) : i ∈ sites := by
  unfold cuts at cut
  split at cut
  · exact consumer_site h cut
  · contradiction

private theorem path_of_segment (seg : Segment rows stops i j) : Path (Edge rows) i j := by
  induction seg with
  | edge e => exact .step e (.refl _)
  | step e _ _ ih => exact .step e ih

private theorem append (p : Path (Edge rows) i j) (q : Path (Edge rows) j k) :
    Path (Edge rows) i k := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

/-- Split at the first cut from the origin. From that cut onward any seed
which reaches it can reach the destination by following just the relays. -/
private theorem split_path (h : check consumers sites tails rows visits starts next = true)
    (site : dst ∈ sites) (p : Path (Edge rows) i dst) :
    ∃ j ∈ sites, (i = j ∨ Segment rows (cuts consumers) i j) ∧
      ∀ seeds, Reaches (row next) seeds j → Reaches (row next) seeds dst := by
  induction p with
  | refl => exact ⟨_, site, .inl rfl, fun _ r => r⟩
  | @step i u dst edge _ ih =>
    obtain ⟨j, hj, seg, relay⟩ := ih site
    by_cases cut : u ∈ cuts consumers
    · refine ⟨u, cut_site h cut, .inr (.edge edge), ?_⟩
      intro seeds reach
      apply relay seeds
      by_cases eq : u = j
      · exact eq ▸ reach
      · exact .step reach ((next_iff h u j).mpr ⟨cut, hj, eq, seg.resolve_left eq⟩)
    · rcases seg with rfl | seg
      · exact ⟨_, hj, .inr (.edge edge), relay⟩
      · exact ⟨_, hj, .inr (.step edge cut seg), relay⟩

/-- All paths, including zero-length ones, are recovered by the closure
of nearest-consumer links from each origin's starts. -/
theorem closure_iff (h : check consumers sites tails rows visits starts next = true)
    (src dst : Nat) :
    Reaches (row next) (row starts src) dst ↔
      src ∈ tails ∧ dst ∈ sites ∧ Path (Edge rows) src dst := by
  constructor
  · intro r
    induction r with
    | seed mem =>
      obtain ⟨tail, site, direct⟩ := (starts_iff h _ _).mp mem
      refine ⟨tail, site, ?_⟩
      rcases direct with rfl | seg
      · exact .refl _
      · exact path_of_segment seg
    | step _ edge ih =>
      obtain ⟨_, site, _, seg⟩ := (next_iff h _ _).mp edge
      exact ⟨ih.1, site, append ih.2.2 (path_of_segment seg)⟩
  · rintro ⟨tail, site, p⟩
    obtain ⟨j, hj, seg, relay⟩ := split_path h site p
    exact relay _ (.seed ((starts_iff h _ _).mpr ⟨tail, hj, seg⟩))

theorem reached_trace (hr : checkReached starts next src order reached = true) :
    order.Nodup ∧ reached.Perm order ∧
      ∀ dst, dst ∈ order ↔ Reaches (row next) (row starts src) dst := by
  simp only [checkReached, Bool.and_eq_true_iff, decide_eq_true_eq] at hr
  exact ⟨ReachCertificate.nodup_of_check hr.1, hr.2, ReachCertificate.exact_of_check hr.1⟩

theorem reached_iff (h : check consumers sites tails rows visits starts next = true)
    (hr : checkReached starts next src order reached = true) (dst : Nat) :
    dst ∈ reached ↔ src ∈ tails ∧ dst ∈ sites ∧ Path (Edge rows) src dst := by
  obtain ⟨_, perm, trace⟩ := reached_trace hr
  rw [perm.mem_iff, trace, closure_iff h]

private theorem union_iff (nd : (starts.map Prod.fst).Nodup) :
    Reaches (row next) (starts.flatMap Prod.snd) dst ↔
      ∃ src, Reaches (row next) (row starts src) dst := by
  constructor
  · intro reach
    induction reach with
    | seed mem =>
      obtain ⟨⟨src, js⟩, entry, target⟩ := List.mem_flatMap.mp mem
      exact ⟨src, .seed ((row_iff nd).mpr ⟨js, entry, target⟩)⟩
    | step _ edge ih =>
      obtain ⟨src, p⟩ := ih
      exact ⟨src, .step p edge⟩
  · rintro ⟨src, reach⟩
    induction reach with
    | seed mem =>
      obtain ⟨js, entry, target⟩ := (row_iff nd).mp mem
      exact .seed (List.mem_flatMap.mpr ⟨(src, js), entry, target⟩)
    | step _ edge ih => exact .step ih edge

theorem live_trace (hl : checkLive starts next order live = true) :
    order.Nodup ∧ live.Perm order ∧
      ∀ dst, dst ∈ order ↔ Reaches (row next) (starts.flatMap Prod.snd) dst := by
  simp only [checkLive, Bool.and_eq_true_iff, decide_eq_true_eq] at hl
  exact ⟨ReachCertificate.nodup_of_check hl.1, hl.2, ReachCertificate.exact_of_check hl.1⟩

/-- Relays::mark uses all starts together. A site can be live even when
it has no direct start, and every live site has a witnessing input. -/
theorem live_iff (h : check consumers sites tails rows visits starts next = true)
    (hl : checkLive starts next order live = true) (dst : Nat) :
    dst ∈ live ↔ dst ∈ sites ∧ ∃ src ∈ tails, Path (Edge rows) src dst := by
  have nd : (starts.map Prod.fst).Nodup := by
    simp only [check, links, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    exact h.1.2.1.1
  obtain ⟨_, perm, trace⟩ := live_trace hl
  rw [perm.mem_iff, trace, union_iff nd]
  simp only [closure_iff h]
  exact ⟨fun ⟨src, tail, site, p⟩ => ⟨site, src, tail, p⟩,
    fun ⟨site, src, tail, p⟩ => ⟨src, tail, site, p⟩⟩

end Yulang.ConsumerReach
