import Fresh.IntervalDeferred

/-!
A role with no possible nominal competitor can contribute a result
bound before its peers are frozen. Probe again without publishing the
component. If none can contribute, settle the lowest components together.
-/
namespace Fresh.Interval.Scc.Constrained
open Online (Round scan pick scan_exact)

def lowest (p : Program) (todo : List Dot) (d : Dot) :=
  todo.all fun u => decide (p.rank d.site.caller ≤ p.rank u.site.caller)

def front (p : Program) (todo : List Dot) := todo.filter (lowest p todo)

variable {p : Program} {todo : List Dot} {d u : Dot}

theorem front_exact (p todo d) : d ∈ front p todo ↔ d ∈ todo ∧
    ∀ u ∈ todo, p.rank d.site.caller ≤ p.rank u.site.caller := by
  simp [front,lowest,List.all_eq_true]

theorem front_dependency (dec : d.site.caller ∈ p.names) (hd : d ∈ front p todo)
    (hu : u ∈ todo) (path : Components.Path p.graph d.site.caller u.site.caller) :
    Components.Path p.graph u.site.caller d.site.caller ∧ u ∈ front p todo := by
  have low := ((front_exact _ _ _).mp hd).2
  have back : Components.Path p.graph u.site.caller d.site.caller := by
    rw [← Components.reach_exact]
    apply Decidable.byContradiction
    intro no
    exact Nat.not_le_of_lt (Program.shorter dec path
      (mt (Components.reach_exact _ _ _).mpr no)) (low _ hu)
  have eq := Program.same_rank ((Program.members_exact _ _ _).mpr ⟨dec,back,path⟩)
  exact ⟨back,(front_exact _ _ _).mpr ⟨hu,by rw [← eq]; exact low⟩⟩

def forced (ms : List Method.Member) (sc : Scopes) (d : Dot) : Bool :=
  (ms.all fun m => decide (m.key ≠ d.site.key)) &&
    (Qualified.unique ((sc d.site.caller).roles d.site.key)).isSome

theorem forced_exact (ms sc d) : forced ms sc d = true ↔
    (∀ m ∈ ms, m.key ≠ d.site.key) ∧ ∃ i, Qualified.Only ((sc d.site.caller).roles d.site.key) i := by
  simp [forced,List.all_eq_true,Option.isSome_iff_exists,Qualified.unique_exact]

/-- The result is independent of the probe, including any lower
    bounds that later rounds may discover. -/
theorem forced_stable {ms sc d} (h : forced ms sc d = true) :
    ∃ i, ∀ p todo a, defer p todo ms sc a d =
      some (.role i ((sc d.site.caller).result i d.site.key)) := by
  obtain ⟨no,i,only⟩ := (forced_exact _ _ _).mp h
  refine ⟨i,?_⟩
  intro p todo a
  let b := p.probe todo a d ms
  have absent : b.NoMember (Online.key d) := fun m cand => no m cand.1 cand.2.1
  unfold defer
  dsimp only
  rw [ite_eq_left ((Method.Block.no_member _ _).mpr absent),Method.Block.select_exact]
  exact ⟨absent,only,rfl⟩

def now (p : Program) (todo : List Dot) (ms : List Method.Member) (sc : Scopes) :=
  let f := forced ms sc
  if (front p todo).any f then fun d => lowest p todo d && f d
  else lowest p todo

def settling (p) (todo : List Dot) (ms sc) := todo.filter (now p todo ms sc)
def rest (p) (todo : List Dot) (ms sc) := todo.filter fun d => !now p todo ms sc d

theorem split_sites (p todo ms sc) :
    (settling p todo ms sc ++ rest p todo ms sc).Perm todo :=
  List.filter_append_perm _ _

theorem settling_subset (p todo ms sc) : settling p todo ms sc ⊆ front p todo := by
  intro d h
  obtain ⟨m,e⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨m,?_⟩
  unfold now at e
  split at e
  · exact (Bool.and_eq_true _ _).mp e |>.1
  · exact e

private theorem front_nonempty (p) (ne : todo ≠ []) : front p todo ≠ [] := by
  suffices ∃ d, d ∈ todo ∧ ∀ u ∈ todo, p.rank d.site.caller ≤ p.rank u.site.caller by
    obtain ⟨d,h⟩ := this
    exact List.ne_nil_of_mem ((front_exact p todo d).mpr h)
  induction todo with
  | nil => contradiction
  | cons d ds ih =>
    by_cases nil : ds = []
    · exact ⟨d,by simp [nil]⟩
    obtain ⟨u,mem,low⟩ := ih nil
    by_cases le : p.rank d.site.caller ≤ p.rank u.site.caller
    · exact ⟨d,List.mem_cons_self,List.forall_mem_cons.mpr
        ⟨Nat.le_refl _,fun v h => Nat.le_trans le (low v h)⟩⟩
    · exact ⟨u,List.mem_cons_of_mem _ mem,List.forall_mem_cons.mpr ⟨Nat.le_of_not_ge le,low⟩⟩

theorem rest_lt (p ms sc) (ne : todo ≠ []) : (rest p todo ms sc).length < todo.length := by
  have nonempty : settling p todo ms sc ≠ [] := by
    unfold settling now
    dsimp only
    split
    · rename_i any
      obtain ⟨d,m,h⟩ := List.any_eq_true.mp any
      obtain ⟨mem,low⟩ := List.mem_filter.mp m
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,Bool.and_eq_true _ _ |>.mpr ⟨low,h⟩⟩)
    · exact front_nonempty p ne
  have size := (split_sites p todo ms sc).length_eq
  rw [List.length_append] at size
  have pos := List.length_pos_iff.mpr nonempty
  omega

def Selection.take (s : Selection) (plan : Plan) : Selection := {s with plan := s.plan ++ plan}
def Selection.keep (s : Selection) (rs : List Guard) : Selection := {s with guards := s.guards ++ rs}

abbrev State := Selection × List Dot

inductive Move (g : Group) (sc : Scopes) (s : Selection) (ds : List Dot) : State → Prop where
  | nominal {b} : Round (s.program g) ds g.registry ds b → b.chosen ≠ [] →
      Move g sc s ds (s.take b.chosen,b.pending)
  | freeze {b rs} : Round (s.program g) ds g.registry ds b → b.chosen = [] →
      Deferred (s.program g) ds g.registry sc (s.fresh g)
        (settling (s.program g) ds g.registry sc) rs →
      Move g sc s ds (s.keep rs,rest (s.program g) ds g.registry sc)

def next (g : Group) (sc : Scopes) (s : Selection) (ds : List Dot) (a : Cache) : Option State :=
  let p := s.program g
  let b := scan (pick p ds g.registry a) ds
  if b.chosen = [] then
    (collect (defer p ds g.registry sc a) (s.fresh g) (settling p ds g.registry sc)).map
      (fun rs => (s.keep rs,rest p ds g.registry sc))
  else some (s.take b.chosen,b.pending)

variable {g : Group} {sc : Scopes} {s : Selection} {st : State}

theorem next_exact {a} (ok : (s.program g).Closed) (ready : (s.program g).Ready todo a) (st) :
    next g sc s todo a = some st ↔ Move g sc s todo st := by
  have round := (scan_exact (ms := g.registry) ok ready todo _).mp rfl
  unfold next
  dsimp only
  constructor
  · split
    · rename_i stuck
      intro h
      obtain ⟨rs,run,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .freeze round stuck ((collect_exact ok ready _ _ _).mp run)
    · rename_i more
      intro h
      cases h; exact .nominal round more
  · intro h
    cases h with
    | nominal r more =>
      rw [(scan_exact ok ready _ _).mpr r,ite_eq_right more]
    | freeze r stuck fb =>
      rw [(scan_exact ok ready _ _).mpr r,ite_eq_left stuck,(collect_exact ok ready _ _ _).mpr fb]
      rfl

theorem Move.progress (h : Move g sc s todo st) (ne : todo ≠ []) :
    st.2.length < todo.length := by
  cases h with
  | nominal r more =>
    have size := r.partition.length_eq
    rw [List.length_append,List.length_map] at size
    have pos := List.length_pos_iff.mpr more
    dsimp only
    omega
  | freeze => exact rest_lt _ _ _ ne

end Fresh.Interval.Scc.Constrained
