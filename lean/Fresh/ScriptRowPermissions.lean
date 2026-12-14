import Fresh.ScriptRowHandlers

/-! Exact summary of a callback with a parent permission. A use of
    the row variable has a finite set of *raw operations* to exclude.
    A path that bypasses a handler restores the operation in the join.
    No enumeration of the actual callback, or bound on weights, is needed. -/
namespace Fresh.Effect.ScriptRows
variable {n : Nat}

def admit (p : Permission) (x : Mark n) : Mark (n+1) :=
  ⟨x.key, Fin.cases (if p.allows x.key then 0 else 1) x.weight⟩

theorem release_admit (p : Permission) (x : Mark n) : release (admit p x) = x := by
  apply Mark.ext rfl
  intro i
  simp [release,admit]

theorem admit_raw (p : Permission) (x : Mark n) (k : Key) :
    admit p x = raw k ↔ x = raw k ∧ p.allows k = true := by
  constructor
  · intro h
    have eq := congrArg release h
    rw [release_admit] at eq
    change x = raw k at eq
    refine ⟨eq,?_⟩
    subst x
    have w := congrArg (fun y : Mark (n+1) => y.weight 0) h
    cases e : p.allows k
    · simp [admit,raw,origin,root,e] at w
    · rfl
  · rintro ⟨rfl,h⟩
    refine Mark.ext rfl ?_
    intro i
    cases i using Fin.cases <;> simp [admit,raw,origin,root,h]

theorem nested (p q : Permission) (x : Mark n) (k : Key) :
    admit q (admit p x) = raw k ↔ x = raw k ∧ p.allows k ∧ q.allows k := by
  rw [admit_raw,admit_raw,and_assoc]

namespace Filtered
variable (g : Filtered)

/-- The same finite graph as for hidden callbacks. The all-paths probe
    ignores subtraction. The other probe skips edges that remove k. -/
def routes (a : Atom) (src : Nat) := Horn.close (g.rules a) [src]

theorem reaches {src dst : Nat} {a : Atom} (h : dst ∈ g.routes a src) :
    dst ∈ g.routes (.formal 0) src := by
  refine Horn.least (P := (· ∈ g.routes (.formal 0) src)) ?_ (Horn.keep _ _) _ h
  intro c hit f
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
  have edge := (List.mem_filter.mp m).1
  exact Horn.closed _ _ _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨edge,rfl⟩,rfl⟩) f

def tests := g.edges.flatMap Edge.blocked

theorem untested (src dst : Nat) {k} (fresh : k ∉ g.tests)
    (h : dst ∈ g.routes (.formal 0) src) : dst ∈ g.routes (.operation k) src := by
  refine Horn.least (P := (· ∈ g.routes (.operation k) src)) ?_ (Horn.keep _ _) _ h
  intro c hit f
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
  have edge := (List.mem_filter.mp m).1
  have pass : e.pass (.operation k) = true :=
    decide_eq_true (fun mem => fresh (List.mem_flatMap.mpr ⟨e,edge,mem⟩))
  exact Horn.closed _ _ _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨edge,pass⟩,rfl⟩) f

def removed (p : Permission) (src dst : Nat) :=
  g.tests.filter fun k => p.allows k && decide (dst ∉ g.routes (.operation k) src)

def probe (x : Mark n) : Atom :=
  if x = raw x.key then .operation x.key else .formal 0

theorem probe_pass (e : Edge) (x : Mark n) : e.pass (probe x) = true ↔ e.forwards x := by
  unfold probe
  split
  · rename_i eq
    simp only [Edge.pass,decide_eq_true_eq,Edge.forwards]
    constructor
    · intro h k mem hit
      exact h ((show x.key = k from congrArg Mark.key hit) ▸ mem)
    · exact fun f m => f x.key m eq
  · rename_i neq
    exact ⟨fun _ k _ eq => neq (by rw [eq];rfl),fun _ => rfl⟩

theorem route_exact (p : Permission) (src dst : Nat) (x : Mark n) :
    dst ∈ g.routes (probe (admit p x)) src ↔
      dst ∈ g.routes (.formal 0) src ∧ ∀ k ∈ g.removed p src dst, x ≠ raw k := by
  constructor
  · intro h
    refine ⟨g.reaches h,?_⟩
    intro k mem eq
    have ok := Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2
    have hit := (admit_raw p x k).mpr ⟨eq,ok.1⟩
    rw [hit] at h
    exact of_decide_eq_true ok.2 (by simpa [probe,raw,origin] using h)
  · rintro ⟨h,no⟩
    unfold probe
    split
    · rename_i eq
      have hit := (admit_raw p x _).mp eq
      by_cases seen : (admit p x).key ∈ g.tests
      · by_cases path : dst ∈ g.routes (.operation (admit p x).key) src
        · exact path
        · exact False.elim (no _ (List.mem_filter.mpr
            ⟨seen,Bool.and_eq_true_iff.mpr ⟨hit.2,decide_eq_true path⟩⟩) hit.1)
      · exact g.untested _ _ seen h
    · exact h

/-- If an intervening function protects this key, then inside that
    function only the unfiltered dependency matters. On return it
    forwards the original occurrence, with the outer permission intact. -/
theorem nested_forward (p q : Permission) (src dst : Nat) (x : Mark n)
    (denied : q.allows x.key = false) :
    (dst ∈ g.routes (probe (admit q (admit p x))) src ∧
      release (admit q (admit p x)) = admit p x) ↔
        dst ∈ g.routes (.formal 0) src := by
  have ne : admit q (admit p x) ≠ raw (admit q (admit p x)).key := by
    intro eq
    have h : q.allows x.key = true := ((admit_raw _ _ _).mp eq).2
    rw [denied] at h
    contradiction
  simp [probe,ne,release_admit]

variable (allow : Atom → Permission) (ρ : Atom → Row n)

def Admissible (r : Nat → Row (n+1)) : Prop :=
  (∀ i a, (i,a) ∈ g.seeds → ∀ x, ρ a x → r i (admit (allow a) x)) ∧
  (∀ e ∈ g.edges, ∀ y, r e.src y → e.forwards y → r e.dst y)

def trace (i : Nat) : Row (n+1) :=
  fun y => ∃ s ∈ g.seeds, ∃ x, ρ s.2 x ∧ admit (allow s.2) x = y ∧
    i ∈ g.routes (probe y) s.1

theorem admissible : g.Admissible allow ρ (g.trace allow ρ) := by
  constructor
  · intro i a mem x h
    exact ⟨(i,a),mem,x,h,rfl,Horn.keep _ _ (.head _)⟩
  · rintro e m y ⟨s,seed,x,h,rfl,reach⟩ pass
    refine ⟨s,seed,x,h,rfl,?_⟩
    apply Horn.closed _ _ ⟨e.dst,[e.src]⟩
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨m,(probe_pass e _).mpr pass⟩,rfl⟩)
    simpa [routes,rules] using reach

theorem minimal {r} (h : g.Admissible allow ρ r) (i y) (p : g.trace allow ρ i y) : r i y := by
  obtain ⟨s,seed,x,m,rfl,reach⟩ := p
  refine Horn.least (P := fun j => r j (admit (allow s.2) x)) ?_ ?_ _ reach
  · intro c edge f
    obtain ⟨e,b,rfl⟩ := List.mem_map.mp edge
    have a := List.mem_filter.mp b
    exact h.2 e a.1 _ (f _ (.head _)) ((probe_pass _ _).mp a.2)
  · intro j eq
    rw [List.mem_singleton] at eq
    subst j
    exact h.1 _ _ seed x m

def summary (i : Nat) : List (Atom × List Key) :=
  (g.seeds.filter fun s => decide (i ∈ g.routes (.formal 0) s.1)).map fun s =>
    (s.2,g.removed (allow s.2) s.1 i)

theorem summary_exact (i : Nat) (x : Mark n) :
    (∃ s ∈ g.summary allow i, ρ s.1 x ∧ ∀ k ∈ s.2, x ≠ raw k) ↔
      ∀ r, g.Admissible allow ρ r → ∃ y, r i y ∧ release y = x := by
  constructor
  · rintro ⟨_,mem,h,no⟩ r model
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
    have a := List.mem_filter.mp m
    have path := (g.route_exact (allow s.2) s.1 i x).mpr ⟨of_decide_eq_true a.2,no⟩
    exact ⟨_,g.minimal allow ρ model i _ ⟨s,a.1,x,h,rfl,path⟩,release_admit _ x⟩
  · intro h
    obtain ⟨_,⟨s,m,y,p,rfl,path⟩,rfl⟩ := h _ (g.admissible allow ρ)
    rw [release_admit]
    have a := (g.route_exact _ _ _ _).mp path
    exact ⟨_,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨m,decide_eq_true a.1⟩,rfl⟩,p,a.2⟩

end Filtered

namespace Covariant

/-- Both arguments are already in the same observation zone. They may
    carry different residuals. This view never changes their weights. -/
def upper (kept released : Row n) (both : Bool) : Row n :=
  fun x => released x ∨ both = true ∧ kept x

theorem absorbs (kept released : Row n) (a b : Bool) :
    join (upper kept released a) (upper kept released b) =
      upper kept released (a || b) := by
  funext x
  apply propext
  cases a <;> cases b <;> simp [upper,join,or_assoc]
  exact ⟨fun p => p.elim (fun h => Or.inl h) (fun h => h.elim Or.inr Or.inl),
    fun p => p.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

theorem includes (kept released : Row n) :
    ∀ x, upper kept released false x → upper kept released true x := by
  simp [upper]
  exact fun _ => Or.inl

theorem reverse_iff (kept released : Row n) :
    (∀ x, upper kept released true x → upper kept released false x) ↔
      ∀ x, kept x → released x := by
  simp [upper]
  exact ⟨fun f x h => f x (Or.inr h),fun f x h => h.elim id (f x)⟩

/-- A protected occurrence can survive even when the released occurrence
    is handled. Widening the display cannot turn one into the other. -/
theorem strict (b : Fin n) (m : Permission) (k : Key) (h : m.allows k = false) :
    let r : Row n := fun x => x = raw k
    let kept := across root (enter root b m) r
    let combined := upper kept r true
    (¬ ∀ x, combined x → upper kept r false x) ∧
      residual combined (raw k) .total = kept := by
  dsimp only
  have invisible : ∀ x, across root (enter root b m) (fun y => y = raw k) x → x ≠ raw k := by
    intro x hx eq
    subst x
    have w := congrArg (fun z : Mark n => z.weight b) hx
    simp [debt,raw,origin,root,h] at w
  constructor
  · rw [reverse_iff]
    intro sub
    have hit : across root (enter root b m) (fun y => y = raw k)
        (move root (enter root b m) (raw k)) := roundtrip _ _ _
    exact invisible _ hit (sub _ hit)
  · funext x
    apply propext
    simp only [residual,Pattern.covers,upper,Bool.true_eq_false,or_false,true_and]
    exact ⟨fun ⟨p,q⟩ => p.resolve_left q,fun p => ⟨Or.inr p,invisible _ p⟩⟩
end Covariant
end Fresh.Effect.ScriptRows
