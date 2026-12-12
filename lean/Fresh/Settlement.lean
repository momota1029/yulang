import Fresh.UnionInference

namespace Fresh.Union
open Components Deferred

/-- A successful lookup alone is insufficient until its dependency has
    been installed in the graph used to compute the current bounds. -/
def settled (d : Registry) (facts : List Fact) (g : Graph) (r : Rule) : Bool :=
  match r.rhs with
  | .dot j k =>
    match choose d (headsAt facts j) k with
    | .ok (_,m) => decide ((r.dst,m) ∈ g)
    | .error _ => false
  | _ => validate d facts r

def Ready (d : Registry) (rs : List Rule) (g : Graph) (root : Nat) :=
  ∀ r ∈ rs, Path g root r.dst → settled d (roundFacts d rs g) g r = true

/-- Checkable without the final graph. This checks method dependencies,
    not the separate value restriction or quantification of local slots. -/
def canClose (d : Registry) (rs : List Rule) (g : Graph) (root : Nat) : Bool :=
  let deps := reachable g root
  let facts := roundFacts d rs g
  rs.all fun r => decide (r.dst ∈ deps → settled d facts g r = true)

theorem canClose_exact (d rs g root) : canClose d rs g root = true ↔ Ready d rs g root := by
  simp only [canClose, Ready, List.all_eq_true, decide_eq_true_eq, reach_exact]

private theorem Ready.dep {d rs g i j} (h : Ready d rs g i) (dep : Path g i j) :
    Ready d rs g j := fun r mem p => h r mem (dep.trans p)

/-- With dependency-first scheduling only the current SCC needs a local test.
    Its immediate external dependencies must themselves be settled. -/
theorem dependency_first (d rs g root) :
    Ready d rs g root ↔
      (∀ r ∈ rs, same g root r.dst = true → settled d (roundFacts d rs g) g r = true) ∧
      (∀ i j, same g root i = true → (i,j) ∈ g → same g root j = false → Ready d rs g j) := by
  constructor
  · intro h
    exact ⟨fun r mem eq => h r mem ((same_exact _ _ _).mp eq).1,
      fun _ _ eq edge _ => h.dep (.next ((same_exact _ _ _).mp eq).1 edge)⟩
  · rintro ⟨here, prior⟩
    have walk {j} (p : Path g root j) : same g root j = true ∨ Ready d rs g j := by
      induction p with
      | refl => exact .inl ((same_exact _ _ _).mpr ⟨.refl,.refl⟩)
      | @next i j _ edge ih =>
        cases eq : same g root j with
        | true => exact .inl rfl
        | false =>
          exact .inr (ih.elim (fun hi => prior i j hi edge eq)
            (fun done => done.dep (.next .refl edge)))
    intro r mem p
    exact (walk p).elim (here r mem) (fun done => done r mem .refl)

private theorem settled_dot {d facts g i j k}
    (h : settled d facts g ⟨i,.dot j k⟩ = true) :
    ∃ x m, Selects d (headsAt facts j) k x m ∧ (i,m) ∈ g := by
  unfold settled at h
  cases e : choose d (headsAt facts j) k with
  | error => simp [e] at h
  | ok p =>
    obtain ⟨x,m⟩ := p
    exact ⟨x,m,(choose_exact _ _ _ _ _).mp e, by simpa [e] using h⟩

private theorem installed {d rs g root} (ok : Ready d rs g root)
    (l : Link) (hl : l ∈ candidates d rs) (path : Path g root l.edge.1)
    (fact : l.guard ∈ roundFacts d rs g) : l.edge ∈ g := by
  obtain ⟨⟨i,rhs⟩, mem, h⟩ := List.mem_flatMap.mp hl
  cases rhs with
  | seed | copy => contradiction
  | dot j k =>
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,m,choice,edge⟩ := settled_dot (ok _ mem path)
    have eq := choice.2.2.1 x ((head_mem _ _ _).mpr fact) n hn
    subst x
    have bound := choice.2.1.2 n hn
    subst n; exact edge

theorem bounds_fixed {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {i} (path : Path g root i) (x) :
    (i,x) ∈ roundFacts d rs g ↔ (i,x) ∈ inferBounds d rs :=
  (local_round_exact base (installed ok) i x path).trans (bounds_exact _ _ _ _).symm

theorem choice_fixed {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {i j k} (path : Path g root i) (mem : (⟨i,.dot j k⟩ : Rule) ∈ rs) :
    ∃ x m, choose d (headsAt (roundFacts d rs g) j) k = .ok (x,m) ∧
      (i,m) ∈ g ∧ Chosen d rs j k x m := by
  obtain ⟨x,m,h,edge⟩ := settled_dot (ok _ mem path)
  have ref : (i,j) ∈ g := base (List.mem_flatMap.mpr ⟨_,mem,by simp⟩)
  have eq (a) : a ∈ headsAt (roundFacts d rs g) j ↔ a ∈ headsAt (inferBounds d rs) j := by
    rw [head_mem, head_mem, bounds_fixed base ok (.next path ref)]
  have sel := (choose_exact _ _ _ _ _).mpr h
  exact ⟨x,m,sel,edge,(choose_bounds _ _ _ _ _ _).mp ((choose_invariant d k x m eq).mp sel)⟩

/-- No later method edge can leave the already checked dependency region. -/
theorem outgoing_fixed {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {i m} (path : Path g root i) (edge : (i,m) ∈ regroup d rs) : (i,m) ∈ g := by
  rcases (graph_exact _ _ _ _).mp edge with h | ⟨j,k,x,mem,hx,hm⟩
  · exact base h
  obtain ⟨y,n,_,old,sel⟩ := choice_fixed base ok path mem
  have eq := sel.2.2.1 x hx m hm
  subst x
  have target := sel.2.1.2 m hm
  subst m; exact old

private theorem old_path {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {h : Graph} (limit : h ⊆ regroup d rs) {a b} (fromRoot : Path g root a)
    (p : Path h a b) : Path g a b := by
  induction p with
  | refl => exact .refl
  | next _ edge ih =>
    exact .next ih (outgoing_fixed base ok (fromRoot.trans ih) (limit edge))

/-- Late incoming references are harmless: a return path would already
    have been present. This applies at every intermediate extension. -/
theorem component_fixed {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {h : Graph} (grow : g ⊆ h) (limit : h ⊆ regroup d rs) (i) :
    same h root i = same g root i := by
  apply Bool.eq_iff_iff.mpr
  rw [same_exact, same_exact]
  constructor
  · rintro ⟨forward, reverse⟩
    have p := old_path base ok limit .refl forward
    exact ⟨p, old_path base ok limit p reverse⟩
  · rintro ⟨a,b⟩; exact ⟨a.mono grow, b.mono grow⟩

theorem initial_safe {d rs root} (ok : canClose d rs (initial rs) root = true) (i) :
    same (regroup d rs) root i = same (initial rs) root i :=
  component_fixed (fun _ h => h) ((canClose_exact _ _ _ _).mp ok)
    (regroup_stable d rs).1 (fun _ h => h) i


theorem stays_ready {d rs g root} (base : initial rs ⊆ g) (ok : Ready d rs g root)
    {h : Graph} (grow : g ⊆ h) (limit : h ⊆ regroup d rs) : Ready d rs h root := by
  have stable (l : Link) (mem : l ∈ candidates d rs) (p : Path h root l.edge.1)
      (fact : l.guard ∈ roundFacts d rs h) : l.edge ∈ h := by
    have edge : l.edge ∈ regroup d rs :=
      (regroup_stable d rs).2.1 _ mem ((bounds_exact _ _ _ _).mpr (round_sound fact))
    exact grow (outgoing_fixed base ok (old_path base ok limit .refl p) edge)
  rintro ⟨i,rhs⟩ mem path
  have localPath : Path g root i := old_path base ok limit .refl path
  cases rhs with
  | seed | copy => exact ok _ mem localPath
  | dot j k =>
    obtain ⟨x,m,_,edge,choice⟩ := choice_fixed base ok localPath mem
    have ref : (i,j) ∈ g := base (List.mem_flatMap.mpr ⟨_, mem, by simp⟩)
    have eq (y) : y ∈ headsAt (inferBounds d rs) j ↔ y ∈ headsAt (roundFacts d rs h) j := by
      rw [head_mem, head_mem, bounds_exact, local_round_exact (fun _ t => grow (base t))
        stable j y (.next path (grow ref))]
    have selected := (choose_invariant d k x m eq).mp ((choose_bounds _ _ _ _ _ _).mpr choice)
    simp [settled, selected, grow edge]

/-- A resolved reference need not block a function forever. -/
theorem final_ready {d group r} (accepted : analyze d group = some r) (i) :
    canClose d (constraints group) r.graph i = true := by
  obtain ⟨valid, graph, _⟩ := (analyze_exact _ _ _).mp accepted
  rw [graph, canClose_exact]
  rintro ⟨dst,rhs⟩ mem _
  cases rhs with
  | seed e =>
    have h : ∃ x, constructor e = some x := valid _ mem
    obtain ⟨x,hx⟩ := h
    simp [settled, validate, hx]
  | copy => rfl
  | dot j k =>
    have h : ∃ x m, Chosen d (constraints group) j k x m := valid _ mem
    obtain ⟨x,m,choice⟩ := h
    have edge := (report_edges accepted dst m).mpr (.inr ⟨j,k,x,mem,choice⟩)
    rw [graph] at edge
    have sel := (choose_bounds _ _ _ _ _ _).mpr choice
    unfold inferBounds at sel
    simp [settled, sel, edge]

end Fresh.Union
