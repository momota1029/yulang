import Fresh.Regroup

namespace Fresh.Union
open Components Deferred Companion Qualified

structure Report where
  graph : Graph
  bounds : List Fact

/-- Intermediate rounds are private to discovery. Only the stabilized graph
    and checked bounds can leave this entry point. -/
def validate (d : Registry) (facts : List Fact) (r : Rule) : Bool :=
  match r.rhs with
  | .seed e => (constructor e).isSome
  | .copy _ => true
  | .dot j k =>
    match choose d (headsAt facts j) k with
    | .ok _ => true
    | .error _ => false

def analyze (d : Registry) (g : Group) : Option Report :=
  let rs := constraints g
  let graph := regroup d rs
  let facts := roundFacts d rs graph
  if rs.all (validate d facts) then some ⟨graph, facts⟩ else none

def Chosen (d : Registry) (rs : List Rule) (j : Nat) (k : String) (x : Owner) (m : Nat) :=
  Has d rs j x ∧ Only (d.methods x k) m ∧
  (∀ y, Has d rs j y → ∀ n ∈ d.methods y k, y = x) ∧
  ∀ y, Has d rs j y → CanCast d y x

def Valid (d : Registry) (rs : List Rule) :=
  ∀ r ∈ rs, match r.rhs with
    | .seed e => ∃ x, constructor e = some x
    | .copy _ => True
    | .dot j k => ∃ x m, Chosen d rs j k x m

theorem choose_bounds (d rs j k x m) :
    choose d (headsAt (inferBounds d rs) j) k = .ok (x,m) ↔ Chosen d rs j k x m := by
  simp only [choose_exact, Selects, head_mem, bounds_exact, Chosen]

private theorem validate_iff (d rs) :
    rs.all (validate d (inferBounds d rs)) = true ↔ Valid d rs := by
  rw [List.all_eq_true]
  unfold Valid
  apply forall_congr'; intro r
  apply forall_congr'; intro _
  unfold validate
  cases r.rhs with
  | seed e => simp [Option.isSome_iff_exists]
  | copy => simp
  | dot j k =>
    simp only [← choose_bounds]
    cases choose d (headsAt (inferBounds d rs) j) k <;> simp
    exact ⟨_,_,rfl⟩

theorem analyze_exact (d g r) :
    analyze d g = some r ↔ Valid d (constraints g) ∧
      r.graph = regroup d (constraints g) ∧ r.bounds = inferBounds d (constraints g) := by
  cases r
  unfold analyze
  change (if (constraints g).all (validate d (inferBounds d (constraints g))) then _ else _) = _ ↔ _
  rw [← validate_iff]
  split
  · rename_i he; simp only [he, true_and, Option.some.injEq, Report.mk.injEq]; exact and_congr eq_comm eq_comm
  · rename_i he; simp only [he]; simp

theorem accepted (d g) : (analyze d g).isSome = true ↔ Valid d (constraints g) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, h⟩; exact ((analyze_exact _ _ _).mp h).1
  · intro h; exact ⟨⟨_, _⟩, (analyze_exact _ _ _).mpr ⟨h, rfl, rfl⟩⟩

theorem report_bounds {d g r} (h : analyze d g = some r) (i x) :
    x ∈ headsAt r.bounds i ↔ Has d (constraints g) i x := by
  rw [((analyze_exact _ _ _).mp h).2.2, head_mem, bounds_exact]

private theorem unique_target {d rs j k x m}
    (ok : ∃ y n, Chosen d rs j k y n) (hx : Has d rs j x) (hm : m ∈ d.methods x k) :
    Chosen d rs j k x m := by
  obtain ⟨y,n,chosen⟩ := ok
  have e := chosen.2.2.1 x hx m hm
  subst x
  have eq := chosen.2.1.2 m hm
  subst m
  exact chosen

/-- Recheck without speculative candidates: every dot must use the unique
    binding selected on the completed receiver union, including its casts. -/
inductive Justified (d : Registry) (rs : List Rule) : Nat → Owner → Prop where
  | value : (⟨i, .seed e⟩ : Rule) ∈ rs → constructor e = some x → Justified d rs i x
  | copy : (⟨i, .copy j⟩ : Rule) ∈ rs → Justified d rs j x → Justified d rs i x
  | dot : (⟨i, .dot j k⟩ : Rule) ∈ rs → Justified d rs j x →
      Chosen d rs j k x m → Justified d rs m y → Justified d rs i y

theorem final_bounds {d g r} (h : analyze d g = some r) (i x) :
    x ∈ headsAt r.bounds i ↔ Justified d (constraints g) i x := by
  rw [report_bounds h]
  have valid := ((analyze_exact _ _ _).mp h).1
  constructor
  · intro fact
    induction fact with
    | value mem eq => exact .value mem eq
    | copy mem _ ih => exact .copy mem ih
    | dot mem hx hm _ ia ib =>
      exact .dot mem ia (unique_target (valid _ mem) hx hm) ib
  · intro fact
    induction fact with
    | value mem eq => exact .value mem eq
    | copy mem _ ih => exact .copy mem ih
    | dot mem _ choice _ ia ib => exact .dot mem ia choice.2.1.1 ib

/-- Successful programs have no dependency on a discarded candidate. -/
theorem report_edges {d g r} (h : analyze d g = some r) (i m) :
    (i,m) ∈ r.graph ↔ (i,m) ∈ initial (constraints g) ∨
    ∃ j k x, (⟨i,.dot j k⟩ : Rule) ∈ constraints g ∧ Chosen d (constraints g) j k x m := by
  obtain ⟨valid, graph, _⟩ := (analyze_exact _ _ _).mp h
  rw [graph, graph_exact]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,k,x,mem,hx,hm⟩
    exact ⟨j,k,x,mem,unique_target (valid _ mem) hx hm⟩
  · rintro ⟨j,k,x,mem,chosen⟩
    exact ⟨j,k,x,mem,chosen.1,chosen.2.1.1⟩

/-- A selected method belongs to the user's component exactly when it
    can reach the user, possibly via further late-bound methods. -/
theorem method_cycle {d g r i j k x m} (h : analyze d g = some r)
    (site : (⟨i,.dot j k⟩ : Rule) ∈ constraints g)
    (chosen : Chosen d (constraints g) j k x m) :
    same r.graph i m = true ↔ Path r.graph m i := by
  have edge := (report_edges h i m).mpr (.inr ⟨j,k,x,site,chosen⟩)
  rw [same_exact]
  exact ⟨And.right, fun p => ⟨.next .refl edge, p⟩⟩

theorem accepted_order (d : Registry) {g h : Group} (eq : ∀ f, f ∈ g ↔ f ∈ h) :
    (analyze d g).isSome = (analyze d h).isSome := by
  have mem (r) : r ∈ constraints g ↔ r ∈ constraints h := by
    simp only [constraints, List.mem_flatMap, eq]
  apply Bool.eq_iff_iff.mpr
  simp only [accepted, Valid, mem, Chosen, has_order _ _ _ mem]

end Fresh.Union
