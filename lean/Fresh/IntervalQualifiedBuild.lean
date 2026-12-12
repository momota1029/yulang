import Fresh.IntervalQualifiedScheme

/-!
Replay the existing bottom-up schedule. Each frame binds one qualified
body. All its members project from that body, and any references to
earlier frames take fresh instances. No evidence enters the schedule.
-/
namespace Fresh.Interval.Scc.Constrained
open LetPoly (Formula)
open Program (members_exact)

abbrev Library := Nat → Scheme

def call (p : Program) (ids : List Nat) (lib : Library) (c : Call) : Scheme :=
  if c.target ∈ ids then .base (.free [.le (p.ty c.target) c.ty])
  else (lib c.target).use c.ty

def body (p : Program) (rs : List Guard) (ids : List Nat) (lib : Library) : Scheme :=
  let cs := p.calls.filter fun c => decide (c.caller ∈ ids)
  let needs := rs.filter fun r => decide (r.dot.site.caller ∈ ids)
  .both (.base (.free (ids.flatMap p.bounds)))
    (.both (.all (cs.map (call p ids lib))) (.all (needs.map Scheme.guard)))

def assemble (p : Program) (rs : List Guard) : Cache → Library
  | [] => fun _ => .base LetPoly.reject
  | f :: tail =>
    let lib := assemble p rs tail
    let shared := body p rs f.ids lib
    fun i => if i ∈ f.ids then .exportAs p.captured (p.ty i) shared else lib i

def Exact (p : Program) (rs : List Guard) (lib : Library) (i : Nat) :=
  ∀ n, p.rank i < n → ∀ mode ρ t,
    (lib i).Offers p.variance mode ρ t ↔ At p rs mode n i ρ t

def Inputs (p : Program) (rs : List Guard) (lib : Library) (i : Nat) :=
  ∀ c ∈ p.calls, c.caller ∈ p.members i → c.target ∉ p.members i → Exact p rs lib c.target

variable {p : Program} {rs : List Guard} {lib : Library} {i n : Nat} {a : Cache}

theorem call_exact (ok : p.Closed) (dec : i ∈ p.names) (inputs : Inputs p rs lib i)
    (height : p.rank i ≤ n) {c} (mem : c ∈ p.calls) (src : c.caller ∈ p.members i) (mode σ) :
    (call p (p.members i) lib c).Sat p.variance mode σ ↔ p.Accepts i (At p rs mode n) σ c := by
  unfold call Program.Accepts
  rw [← members_exact]
  by_cases inside : c.target ∈ p.members i
  · simp [inside,Scheme.base_exact,Formula.free_exact,Center.Satisfies,Center.Meaning]
  · have lt := Nat.lt_of_lt_of_le (Program.earlier ok dec mem src inside) height
    simp only [inside,↓reduceIte,Scheme.use_exact,inputs c mem src inside n lt,
      false_and,false_or,not_false_eq_true,true_and]

theorem body_exact (ok : p.Closed) (dec : i ∈ p.names) (inputs : Inputs p rs lib i)
    (height : p.rank i ≤ n) (mode σ) :
    (body p rs (p.members i) lib).Sat p.variance mode σ ↔ p.Checks i (At p rs mode n) σ ∧
      ∀ r ∈ rs, p.Inside i r.dot.site.caller → r.Required p.variance mode σ := by
  simp only [body,Scheme.both_exact,Scheme.base_exact,Formula.free_exact,Center.Satisfies,
    List.forall_mem_flatMap,Scheme.all_exact,List.forall_mem_map,List.forall_mem_filter,
    decide_eq_true_eq,Scheme.guard_exact,Program.Checks,← members_exact,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_left'
  exact forall_congr' fun c => forall_congr' fun e => forall_congr' fun src =>
    call_exact ok dec inputs height e src mode σ

theorem assemble_exact (ok : p.Closed) (built : p.Built a)
    (hit : (fetch a i).isSome = true) : Exact p rs (assemble p rs a) i := by
  induction built generalizing i with
  | nil => contradiction
  | @push old root _ _ _ ready ih =>
    by_cases mem : i ∈ p.members root
    · have dec := ((members_exact _ _ _).mp mem).1
      have eq := Program.same_members mem
      have inputs : Inputs p rs (assemble p rs old) i := by
        unfold Inputs
        rw [eq]
        exact fun c e src out => ih (ready c e src out)
      rintro (_|n) height mode ρ t
      · exact False.elim (Nat.not_lt_zero _ height)
      simp only [assemble,Program.frame,← eq,Program.self dec,↓reduceIte,Scheme.export_exact,
        body_exact ok dec inputs (Nat.le_of_lt_succ height),At,dec,true_and,and_assoc]
    · simp only [fetch,Program.frame,mem,↓reduceIte] at hit
      intro n height mode ρ t
      simp only [assemble,Program.frame,mem,↓reduceIte]
      exact ih hit n height mode ρ t

theorem absent {i} (h : fetch a i = none) :
    assemble p rs a i = .base LetPoly.reject := by
  induction a with
  | nil => rfl
  | cons f tail ih =>
    by_cases mem : i ∈ f.ids
    · simp [fetch,mem] at h
    · simp only [fetch,mem,↓reduceIte] at h
      simp only [assemble,mem,↓reduceIte,ih h]

theorem scheme_exact (ok : p.Closed) (rs i mode ρ t) :
    (assemble p rs p.schedule i).Offers p.variance mode ρ t ↔ Instance p rs mode i ρ t := by
  obtain ⟨b,full⟩ := Program.scheduled ok
  cases e : fetch p.schedule i with
  | none =>
    rw [absent e]
    constructor
    · rintro ⟨q,h,o⟩
      obtain rfl := List.mem_singleton.mp h
      exact False.elim (LetPoly.reject_exact _ _ o)
    · rintro ⟨n,h⟩
      have hit := full i (Program.declared ⟨n,forget h⟩)
      rw [e] at hit; contradiction
  | some q =>
    have ex := assemble_exact (rs := rs) (i := i) ok b (by simp [e])
    constructor
    · intro o
      exact ⟨_,(ex _ (Nat.lt_succ_self _) mode ρ t).mp o⟩
    · rintro ⟨k,h⟩
      exact (ex (p.rank i + k + 1) (by omega) mode ρ t).mpr (higher h (by omega))

end Fresh.Interval.Scc.Constrained
