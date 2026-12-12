import Fresh.Scheme

/-!
One pure nonrecursive let. The caller selects the generalization path.
Compute the fresh range from the entire symbolic environment before the
outer slots have solutions. Only the local part is rechecked at each use.
-/
namespace Fresh.Capture

structure Package where
  start : Nat
  arity : Nat
  shared : List Constraint
  perUse : Output
  deriving Repr

def refs : Symbolic → List Nat
  | .ground _ => []
  | .param i => [i]
  | .arr i t => i :: refs t
  | .field _ t | .select _ t => refs t
  | .join s t | .result s t => refs s ++ refs t

def deps : Constraint → List Nat
  | .impossible => []
  | .boolean t | .has _ t => refs t
  | .callable f a => refs f ++ refs a

def captured (Δ : List Symbolic) := Δ.flatMap refs

private def limit (is : List Nat) := is.foldr (fun i n => max (i+1) n) 0

def first (Δ : List Symbolic) := limit (captured Δ)

def outerOnly (n : Nat) (is : List Nat) := is.all (· < n)

/-- Keep the outer indices available for clients checking additional bounds. -/
def collect (Δ : List Symbolic) (e : Raw) : List Nat × Package :=
  let outer := captured Δ
  let n := limit outer
  let o := generate Δ n e
  let (shared, perUse) := o.constraints.partition fun c => outerOnly n (deps c)
  (outer, ⟨n, e.slots, shared, ⟨o.body, perUse⟩⟩)

def prepare (Δ : List Symbolic) (e : Raw) : Package := (collect Δ e).2

def concrete (ρ : Assignment) (Δ : List Symbolic) := Δ.map (Symbolic.eval ρ)

def extend (n : Nat) (ρ : Assignment) (xs : List Input) : Assignment :=
  fun i => if i < n then ρ i else assign xs (i-n)

def Package.runLocal (s : Package) (ρ : Assignment) (xs : List Input) : Option Ty :=
  if xs.length = s.arity then s.perUse.run (extend s.start ρ xs) else none

/-- The first assignment always checks the RHS. Return its type first and
    the use types in order. Failure at any position rejects the whole batch. -/
def Package.run (s : Package) (ρ : Assignment) (rhs : List Input) (uses : List (List Input)) :=
  if s.shared.all (Constraint.check ρ) then
    (rhs :: uses).mapM (s.runLocal ρ)
  else none

private theorem lt_limit {i is} (h : i ∈ is) : i < limit is := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem captured_lt {Δ i} (h : i ∈ captured Δ) : i < first Δ := lt_limit h

theorem local_slot (n ρ xs j) : extend n ρ xs (n+j) = assign xs j := by
  simp [extend, Nat.not_lt_of_le (Nat.le_add_right n j)]

theorem shared_slot {Δ i} (h : i ∈ captured Δ) (ρ xs) :
    extend (first Δ) ρ xs i = ρ i := ite_eq_left (captured_lt h)

theorem eval_fixed {t ρ τ} (h : ∀ i ∈ refs t, ρ i = τ i) :
    Symbolic.eval ρ t = Symbolic.eval τ t := by
  induction t <;> simp only [refs, List.forall_mem_cons, List.forall_mem_append] at h <;>
    simp_all [Symbolic.eval]

theorem concrete_fixed (Δ ρ xs) :
    concrete (extend (first Δ) ρ xs) Δ = concrete ρ Δ := by
  apply List.map_congr_left
  exact fun t ht => eval_fixed fun i hi =>
    shared_slot (List.mem_flatMap.mpr ⟨t, ht, hi⟩) _ _

theorem check_fixed {c ρ τ} (h : ∀ i ∈ deps c, ρ i = τ i) :
    Constraint.check ρ c = Constraint.check τ c := by
  cases c <;> simp only [deps, List.forall_mem_append] at h
  · rfl
  · simp only [Constraint.check, eval_fixed h]
  · simp only [Constraint.check, eval_fixed h.1, eval_fixed h.2]
  · simp only [Constraint.check, eval_fixed h]

theorem outer_iff (n is) : outerOnly n is = true ↔ ∀ i ∈ is, i < n := by
  simp [outerOnly, List.all_eq_true]

/-- Partitioning keeps each shared obligation once. Mixed obligations keep
    both operands and are checked under the extended assignment. -/
theorem split_exact {α : Type} (ids : α → List Nat) (P : Assignment → α → Prop)
    (fixed : ∀ a ρ τ, (∀ i ∈ ids a, ρ i = τ i) → (P ρ a ↔ P τ a))
    (n ρ xs) (cs : List α) :
    let parts := cs.partition fun a => outerOnly n (ids a)
    (∀ a ∈ cs, P (extend n ρ xs) a) ↔
      (∀ a ∈ parts.1, P ρ a) ∧ (∀ a ∈ parts.2, P (extend n ρ xs) a) := by
  simp only [List.partition_eq_filter_filter, List.mem_filter, Function.comp_apply,
    Bool.not_eq_true']
  have same (a) (h : outerOnly n (ids a) = true) :=
    fixed a (extend n ρ xs) ρ fun i hi => ite_eq_left ((outer_iff _ _).mp h i hi)
  constructor
  · intro ok
    exact ⟨fun a m => (same a m.2).mp (ok a m.1), fun a m => ok a m.1⟩
  · rintro ⟨left,right⟩ a ha
    cases h : outerOnly n (ids a) with
    | true => exact (same a h).mpr (left a ⟨ha,h⟩)
    | false => exact right a ⟨ha,h⟩

private def supported (P : Nat → Prop) (o : Output) :=
  (∀ i ∈ refs o.body, P i) ∧ ∀ c ∈ o.constraints, ∀ i ∈ deps c, P i

private theorem generated {P : Nat → Prop} {Δ : List Symbolic} {n : Nat} (e : Raw)
    (env : ∀ t ∈ Δ, ∀ i ∈ refs t, P i)
    (fresh : ∀ i, n ≤ i → i < n + e.slots → P i) :
    supported P (generate Δ n e) := by
  induction e generalizing Δ n with
  | var i =>
    cases h : Δ[i]? with
    | none => simp [generate, h, supported, refs, deps]
    | some t => simpa [generate, h, supported] using env t (List.mem_of_getElem? h)
  | lit => simp [generate, supported, refs]
  | lam b ih =>
    simp only [Raw.slots] at fresh
    have p := fresh n (Nat.le_refl _) (by omega)
    have hb := ih (Δ := .param n :: Δ) (n := n+1)
      (List.forall_mem_cons.mpr ⟨by simp [refs, p], env⟩) (fun i a b => fresh i (by omega) (by omega))
    simpa [generate, supported, refs, p] using hb
  | record k v ih =>
    simpa only [generate, supported, refs] using ih env fresh
  | get a k ih =>
    obtain ⟨body, cs⟩ := ih env fresh
    simp only [supported, generate, refs, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨body, cs, body⟩
  | app f a fi ai =>
    simp only [Raw.slots] at fresh
    obtain ⟨fb, fc⟩ := fi (n := n) env fun i lo hi => fresh i lo (by omega)
    obtain ⟨ab, ac⟩ := ai (n := n+f.slots) env fun i lo hi => fresh i (by omega) (by omega)
    simp only [supported, generate, refs, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨fb, ab⟩, ⟨fc, ac⟩, List.forall_mem_append.mpr ⟨fb, ab⟩⟩
  | branch c a b ci ai bi =>
    simp only [Raw.slots] at fresh
    obtain ⟨cb, cc⟩ := ci (n := n) env fun i lo hi => fresh i lo (by omega)
    obtain ⟨ab, ac⟩ := ai (n := n+c.slots) env fun i lo hi => fresh i (by omega) (by omega)
    obtain ⟨bb, bc⟩ := bi (n := n+c.slots+a.slots) env fun i lo hi =>
      fresh i (by omega) (by omega)
    simp only [supported, generate, refs, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨ab, bb⟩, ⟨⟨cc, cb⟩, ac⟩, bc⟩

/-- Even with gaps in the outer numbering, every slot actually mentioned
    by the generated type or a constraint has exactly one origin. -/
theorem origins (Δ e) :
    let n := first Δ
    let o := generate Δ n e
    ∀ i ∈ refs o.body ++ o.constraints.flatMap deps,
      (i < n ↔ i ∈ captured Δ) ∧ (i ∉ captured Δ ↔ n ≤ i ∧ i < n + e.slots) := by
  have h := generated (P := fun i =>
      i ∈ captured Δ ∨ (first Δ ≤ i ∧ i < first Δ + e.slots)) (Δ := Δ) (n := first Δ) e
    (fun t ht i hi => .inl (List.mem_flatMap.mpr ⟨t,ht,hi⟩))
    (fun _ lo hi => .inr ⟨lo,hi⟩)
  intro n o i hi
  have mem : i ∈ captured Δ ∨ (n ≤ i ∧ i < n + e.slots) := by
    rcases List.mem_append.mp hi with m | m
    · exact h.1 _ m
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp m
      exact h.2 c hc i hm
  rcases mem with m | ⟨lo,hi⟩
  · have bound : i < n := captured_lt m
    simp [m, bound, Nat.not_le_of_lt bound]
  · have ne : i ∉ captured Δ := fun h => Nat.not_lt_of_le lo (captured_lt h)
    simp [ne, lo, hi, Nat.not_lt_of_le lo]

end Fresh.Capture
