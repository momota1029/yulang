import Fresh.Bounds
import Fresh.Split

namespace Fresh.Union
open Horn Components Deferred Companion

/-- Syntactic references include the expression producing a receiver. -/
def initial (rs : List Rule) : Graph :=
  rs.flatMap fun r => match r.rhs with
    | .seed _ => []
    | .copy j | .dot j _ => [(r.dst, j)]

structure Link where
  guard : Fact
  edge : Nat × Nat

/-- An edge to a method body is enabled by its receiver bound alone. The
    body need not yet have a return bound (it may call back into the user). -/
def candidates (d : Registry) (rs : List Rule) : List Link :=
  rs.flatMap fun r => match r.rhs with
    | .dot j k => (vocabulary rs).flatMap fun x =>
      (d.methods x k).map fun m => ⟨(j,x), (r.dst,m)⟩
    | _ => []

def available (d : Registry) (rs : List Rule) (g : Graph) :=
  (program d rs).filter fun r =>
    r.needs.all fun a => decide ((r.head.1, a.1) ∈ g)

def roundFacts (d : Registry) (rs : List Rule) (g : Graph) :=
  splitSolve Prod.fst g (available d rs g)

private theorem covers (d rs g) : Covers Prod.fst g (available d rs g) := by
  intro r m a h
  have edges := List.all_eq_true.mp (List.mem_filter.mp m).2
  exact .next .refl (of_decide_eq_true (edges a h))

theorem round_sound {d rs g i x} (h : (i,x) ∈ roundFacts d rs g) : Has d rs i x := by
  apply (summary_exact _ _ _ _).mp
  exact Horn.least (P := (· ∈ summary d rs)) (rs := available d rs g)
    (fun r m => closed (program d rs) [] r (List.mem_filter.mp m).1) (by simp)
    _ ((split_exact (covers _ _ _) _).mp h)

def Stable (d : Registry) (rs : List Rule) (g : Graph) :=
  ∀ l ∈ candidates d rs, l.guard ∈ roundFacts d rs g → l.edge ∈ g

/-- Saturation only needs to hold in the dependencies of the requested binding. -/
theorem local_round_exact {d rs g root} (base : initial rs ⊆ g)
    (ok : ∀ l ∈ candidates d rs, Path g root l.edge.1 →
      l.guard ∈ roundFacts d rs g → l.edge ∈ g)
    (i x) (path : Path g root i) :
    (i,x) ∈ roundFacts d rs g ↔ Has d rs i x := by
  refine ⟨round_sound, ?_⟩
  intro h
  have fire (r : Clause Fact) (mem : r ∈ program d rs)
      (pre : ∀ a ∈ r.needs, a ∈ roundFacts d rs g ∧ (r.head.1,a.1) ∈ g) :
      r.head ∈ roundFacts d rs g := by
    apply (split_exact (covers d rs g) _).mpr
    apply closed _ _ r
    · exact List.mem_filter.mpr ⟨mem, List.all_eq_true.mpr fun a ha =>
        decide_eq_true (pre a ha).2⟩
    · exact fun a ha => (split_exact (covers d rs g) _).mp (pre a ha).1
  induction h with
  | @value i e a mem eq =>
    apply fire ⟨(i,a), []⟩ _ (by simp)
    exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨a, by simp [eq], rfl⟩⟩
  | @copy i j a mem pre ih =>
    apply fire ⟨(i,a), [(j,a)]⟩
    · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨a, finite_heads pre, rfl⟩⟩
    · intro p hp
      simp at hp; subst p
      have ref : (i,j) ∈ g := base (List.mem_flatMap.mpr ⟨_, mem, by simp⟩)
      exact ⟨ih (.next path ref), ref⟩
  | @dot i j k a m b mem ha hm hb ia ib =>
    have link : (⟨(j,a), (i,m)⟩ : Link) ∈ candidates d rs :=
      List.mem_flatMap.mpr ⟨_, mem, List.mem_flatMap.mpr ⟨a, finite_heads ha,
        List.mem_map.mpr ⟨m, hm, rfl⟩⟩⟩
    have ref : (i,j) ∈ g := base (List.mem_flatMap.mpr ⟨_, mem, by simp⟩)
    have recv := ia (.next path ref)
    have target : (i,m) ∈ g := ok _ link path recv
    apply fire ⟨(i,b), [(j,a),(m,b)]⟩
    · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_flatMap.mpr ⟨a, finite_heads ha,
        List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨b, finite_heads hb, rfl⟩⟩⟩⟩
    · intro p hp; simp at hp; rcases hp with rfl | rfl
      · exact ⟨recv, ref⟩
      · exact ⟨ib (.next path target), target⟩

theorem round_exact {d rs g} (base : initial rs ⊆ g) (ok : Stable d rs g) (i x) :
    (i,x) ∈ roundFacts d rs g ↔ Has d rs i x :=
  local_round_exact base (fun l hl _ => ok l hl) i x .refl

private def pending (ls : List Link) (l : Link) :=
  ls.filter fun a => decide (a.edge ≠ l.edge)

private def ready (facts : List Fact) (g : Graph) (l : Link) :=
  decide (l.edge ∉ g ∧ l.guard ∈ facts)

def grow (d : Registry) (rs : List Rule) (g : Graph) (ls : List Link) : Graph :=
  let facts := roundFacts d rs g
  match _h : ls.find? (ready facts g) with
  | none => g
  | some l => grow d rs (l.edge :: g) (pending ls l)
termination_by ls.length
decreasing_by
  unfold pending
  simp_wf
  exact ⟨l, List.mem_of_find?_eq_some _h, rfl⟩

def regroup (d : Registry) (rs : List Rule) : Graph :=
  grow d rs (initial rs) (candidates d rs)

def discovered (d : Registry) (rs : List Rule) (edge : Nat × Nat) :=
  edge ∈ initial rs ∨ ∃ l ∈ candidates d rs, l.edge = edge ∧ Has d rs l.guard.1 l.guard.2

private theorem grow_ok (d rs g ls)
    (old : initial rs ⊆ g) (justified : ∀ e ∈ g, discovered d rs e)
    (sub : ls ⊆ candidates d rs)
    (all : ∀ l ∈ candidates d rs, l.edge ∈ g ∨ l ∈ ls) :
    let out := grow d rs g ls
    initial rs ⊆ out ∧ Stable d rs out ∧ ∀ e ∈ out, discovered d rs e := by
  fun_induction grow with
  | case1 g ls facts h =>
    refine ⟨old, ?_, justified⟩
    intro l mem fact
    by_cases edge : l.edge ∈ g
    · exact edge
    · exact False.elim (List.find?_eq_none.mp h l ((all _ mem).resolve_left edge)
        (decide_eq_true ⟨edge, fact⟩))
  | case2 g ls facts l h ih =>
    have valid : l.edge ∉ g ∧ l.guard ∈ facts := of_decide_eq_true (show ready facts g l = true from List.find?_some h)
    apply ih
    · exact fun _ m => List.mem_cons_of_mem _ (old m)
    · intro e m
      rcases List.mem_cons.mp m with rfl | prev
      · exact .inr ⟨l, sub (List.mem_of_find?_eq_some h), rfl, round_sound valid.2⟩
      · exact justified _ prev
    · exact fun _ m => sub (List.mem_filter.mp m).1
    · intro a m
      rcases all _ m with prev | left
      · exact .inl (List.mem_cons_of_mem _ prev)
      · by_cases e : a.edge = l.edge
        · exact .inl (List.mem_cons.mpr (.inl e))
        · exact .inr (List.mem_filter.mpr ⟨left, decide_eq_true e⟩)

theorem regroup_stable (d rs) :
    initial rs ⊆ regroup d rs ∧ Stable d rs (regroup d rs) ∧
    ∀ e ∈ regroup d rs, discovered d rs e :=
  grow_ok d rs _ _ (fun _ h => h) (fun _ h => .inl h) (fun _ h => h) (fun _ h => .inr h)

def inferBounds (d : Registry) (rs : List Rule) :=
  roundFacts d rs (regroup d rs)

theorem bounds_exact (d rs i x) : (i,x) ∈ inferBounds d rs ↔ Has d rs i x :=
  round_exact (regroup_stable d rs).1 (regroup_stable d rs).2.1 i x

theorem split_eq_batch (d rs i x) :
    (i,x) ∈ inferBounds d rs ↔ (i,x) ∈ summary d rs :=
  (bounds_exact _ _ _ _).trans (summary_exact _ _ _ _).symm

theorem graph_exact (d rs i m) : (i,m) ∈ regroup d rs ↔
    (i,m) ∈ initial rs ∨ ∃ j k x, (⟨i, .dot j k⟩ : Rule) ∈ rs ∧
      Has d rs j x ∧ m ∈ d.methods x k := by
  obtain ⟨old, stable, justified⟩ := regroup_stable d rs
  constructor
  · intro mem
    rcases justified _ mem with h | ⟨l, hl, eq, fact⟩
    · exact .inl h
    obtain ⟨⟨dst,rhs⟩, hr, h⟩ := List.mem_flatMap.mp hl
    cases rhs with
    | seed | copy => contradiction
    | dot j k =>
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      cases eq
      exact .inr ⟨j,k,x,hr,fact,hb⟩
  · rintro (mem | ⟨j,k,x,mem,hx,hm⟩)
    · exact old mem
    · apply stable ⟨(j,x),(i,m)⟩
      · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_flatMap.mpr ⟨x, finite_heads hx,
          List.mem_map.mpr ⟨m, hm, rfl⟩⟩⟩
      · exact (bounds_exact _ _ _ _).mpr hx

private theorem transfer {d rs us i x} (sub : rs ⊆ us) (h : Has d rs i x) :
    Has d us i x := by
  induction h with
  | value mem eq => exact .value (sub mem) eq
  | copy mem _ ih => exact .copy (sub mem) ih
  | dot mem _ hm _ ia ib => exact .dot (sub mem) ia hm ib

theorem has_order (d i x) {rs us} (eq : ∀ r, r ∈ rs ↔ r ∈ us) :
    Has d rs i x ↔ Has d us i x :=
  ⟨transfer (fun r => (eq r).mp), transfer (fun r => (eq r).mpr)⟩

theorem component_order (d i j) {rs us : List Rule} (eq : ∀ r, r ∈ rs ↔ r ∈ us) :
    same (regroup d rs) i j = same (regroup d us) i j := by
  have mem (e) : e ∈ regroup d rs ↔ e ∈ regroup d us := by
    obtain ⟨a,b⟩ := e
    simp only [graph_exact, initial, List.mem_flatMap, eq, has_order _ _ _ eq]
  have path (a b) : Path (regroup d rs) a b ↔ Path (regroup d us) a b :=
    ⟨fun h => h.mono (fun e => (mem e).mp), fun h => h.mono (fun e => (mem e).mpr)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [same_exact, path]

end Fresh.Union
