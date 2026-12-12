import Fresh.LinkedTyping

/-!
The final reference graph includes both edges of a selection. Count
reachable declarations to bound the height of a cross-component proof.
-/
namespace Fresh.BodySource.Program
open Deferred Components Fresh.Union RecBlock

def resolve (p : Program) : Option Report := do
  let r ← analyze p.registry p.group
  if r.graph.all (fun e => p.block.declared e.2) then some r else none

def support (p : Program) (g : Graph) (i : Nat) :=
  (p.group.map Prod.fst).filter fun j => decide (j ∈ reachable g i)

def rank (p : Program) (g : Graph) (i : Nat) := (p.support g i).length

variable {p : Program} {r : Report} {i j k : Nat}

theorem resolve_exact (p : Program) (r : Report) :
    p.resolve = some r ↔ analyze p.registry p.group = some r ∧ p.Closed := by
  have check {a} (h : analyze p.registry p.group = some a) :
      a.graph.all (fun e => p.block.declared e.2) = true ↔ p.Closed := by
    rw [List.all_eq_true]
    constructor
    · intro ok
      refine ⟨(valid_exact _ _).mp ((analyze_exact _ _ _).mp h).1,?_⟩
      exact fun i b mem j ref => (p.block.declared_exact j).mp
        (ok (i,j) ((dependencies h i j).mpr ⟨b,mem,ref⟩))
    · rintro closed ⟨i,j⟩ mem
      obtain ⟨b,m,ref⟩ := (dependencies h i j).mp mem
      exact (p.block.declared_exact j).mpr (closed.2 i b m j ref)
  unfold resolve
  cases h : analyze p.registry p.group with
  | none => simp
  | some a => simp [check h, and_comm]

theorem Closed.resolved (h : p.Closed) : ∃ r, p.resolve = some r :=
  ⟨⟨p.block.finalGraph,inferBounds p.registry p.block.rules⟩,
   (p.resolve_exact _).mpr ⟨(analyze_exact _ _ _).mpr ⟨(valid_exact _ _).mpr h.1,rfl,rfl⟩,h⟩⟩

theorem resolved_stage (h : p.resolve = some r) (i) : p.block.Stage r.graph i := by
  have a := ((p.resolve_exact _).mp h).1
  have eq := ((analyze_exact _ _ _).mp a).2.1
  refine ⟨?_,(canClose_exact _ _ _ _).mp (final_ready a i),?_⟩
  · rw [eq]
    exact (regroup_stable _ _).1
  · rw [eq]
    exact fun _ edge => edge

theorem paths (h : p.resolve = some r) (i j) :
    Path r.graph i j ↔ Walk p.registry p.group i j := by
  have stage := resolved_stage h i
  exact paths_at stage.base stage.ready stage.limit .refl j

theorem same_inside (h : p.resolve = some r) (dec : p.block.Declared j) :
    same r.graph i j = true ↔ p.block.Inside i j := by
  rw [same_exact,paths h,paths h,Block.Inside,and_iff_right dec]
  rfl

theorem rank_le (p : Program) (g i) : p.rank g i ≤ p.group.length := by
  unfold rank support
  simpa only [List.length_map] using (List.length_filter_le (fun j => decide (j ∈ reachable g i)) (p.group.map Prod.fst))

theorem rank_equal (h : p.resolve = some r) (inside : p.block.Inside i j) :
    p.rank r.graph i = p.rank r.graph j := by
  unfold rank support
  congr 1
  apply List.filter_congr
  intro k _
  simp only [decide_eq_decide,reach_exact]
  exact ⟨Path.trans ((paths h _ _).mpr inside.2.2),Path.trans ((paths h _ _).mpr inside.2.1)⟩

private theorem shorter {g : Graph} (dec : p.block.Declared i)
    (path : Path g i j) (no : ¬ Path g j i) : p.rank g j < p.rank g i := by
  have sub : (p.support g j).Sublist (p.support g i) := by
    have eq : (p.support g i).filter (fun x => decide (x ∈ reachable g j)) =
        p.support g j := by
      rw [support,List.filter_filter]
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,reach_exact]
      exact ⟨And.left,fun t => ⟨t,path.trans t⟩⟩
    rw [← eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have present : i ∈ p.support g i := by
    obtain ⟨a,ha⟩ := dec
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(i,a),ha,rfl⟩,
      decide_eq_true ((reach_exact _ _ _).mpr .refl)⟩
  rw [← sub.eq_of_length_le le] at present
  exact no ((reach_exact _ _ _).mp (of_decide_eq_true (List.mem_filter.mp present).2))

/-- Every edge either stays in the shared component or leads strictly
    downwards, even when the destination was found by method selection. -/
theorem rank_lt (h : p.resolve = some r) (dec : p.block.Declared i)
    (inside : p.block.Inside i k) {b} (mem : (k,b) ∈ p.group)
    (ref : Ref p.registry p.group b j) (out : ¬ p.block.Inside i j) :
    p.rank r.graph j < p.rank r.graph i := by
  have forward := Walk.next inside.2.1 mem ref
  have no : ¬ Walk p.registry p.group j i :=
    fun back => out ⟨((p.resolve_exact _).mp h).2.2 _ _ mem _ ref,forward,back⟩
  have path := (paths h _ _).mpr forward
  exact shorter dec path (mt (paths h j i).mp no)

def Global (p : Program) (σ : Assumptions) :=
  ∀ i b, (i,b) ∈ p.group → p.BodyOK (fun j s => s = σ j) (σ i).arg b (σ i).out.ty

/-- All calls reachable from the requested SCC are resolved, with
    declarations for their destinations. Other components may be pending. -/
structure Region (p : Program) (g : Graph) (root : Nat) : Prop extends p.block.Stage g root where
  declared : ∀ j, Path g root j → p.block.Declared j

theorem region_final (h : p.resolve = some r) (dec : p.block.Declared i) :
    p.Region r.graph i := by
  refine ⟨resolved_stage h i,?_⟩
  intro j path
  cases path with
  | refl => exact dec
  | next _ edge =>
    obtain ⟨a,c⟩ := (p.resolve_exact _).mp h
    obtain ⟨b,mem,ref⟩ := (dependencies a _ _).mp edge
    exact c.2 _ b mem _ ref

/-- A simultaneous typing can be split into a finite tree of SCC
    instantiations. Each external occurrence gets a separate subtree. -/
theorem Region.split {g root} {σ : Assumptions} (s : p.Region g root)
    (ok : ∀ j b, (j,b) ∈ p.group → Path g root j →
      p.BodyOK (fun k z => z = σ k) (σ j).arg b (σ j).out.ty)
    (path : Path g root i) {n} (bound : p.rank g i < n) : p.At n i (σ i) := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ n ih =>
    have dec := s.declared _ path
    refine ⟨dec,σ,rfl,?_⟩
    intro k b mem inside
    have pk := path.trans ((paths_at s.base s.ready s.limit path k).mpr inside.2.1)
    apply (ok k b mem pk).map
    rintro j ref z rfl
    refine ⟨_,?_,.refl _⟩
    have walk := Walk.next inside.2.1 mem ref
    have forward := (paths_at s.base s.ready s.limit path j).mpr walk
    have pj := path.trans forward
    by_cases back : i ∈ reachable g j
    · exact .inl ⟨⟨s.declared j pj,walk,
        (paths_at s.base s.ready s.limit pj i).mp ((reach_exact _ _ _).mp back)⟩,rfl⟩
    · have no := mt (reach_exact g j i).mpr back
      have lt := shorter dec forward no
      refine .inr ⟨fun hj => no ((paths_at s.base s.ready s.limit pj i).mpr hj.2.2),?_⟩
      exact ih pj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ bound))

theorem Global.split {σ} (ok : p.Global σ) (h : p.resolve = some r)
    (dec : p.block.Declared i) {n} (bound : p.rank r.graph i < n) :
    p.At n i (σ i) :=
  (region_final h dec).split (σ := σ) (fun j b m _ => ok j b m) .refl bound

theorem Global.instance_of {σ} (ok : p.Global σ) (closed : p.Closed)
    (dec : p.block.Declared i) : p.Instance i (σ i) := by
  obtain ⟨r,h⟩ := closed.resolved
  exact ⟨p.group.length+1,ok.split h dec (Nat.lt_succ_of_le (p.rank_le _ _))⟩

end Fresh.BodySource.Program
