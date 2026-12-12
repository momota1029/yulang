import Fresh.EffectOpenGrowth

/-! A field may promise a fixed row and any number of rigid row
    parameters. A finite subtraction on the inferred side cannot hide
    an unpromised parameter. Its caller can choose a fresh operation. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure Bound (n : Nat) where
  fixed : Events n
  params : List Nat

def Bound.row (b : Bound n) (ε : Requests n) : Events n :=
  b.fixed ++ b.params.flatMap fun i => (ε i).map Entry.mark

theorem Bound.member (b : Bound n) (ε o) : o ∈ b.row ε ↔
    o ∈ b.fixed ∨ ∃ i ∈ b.params, o ∈ (ε i).map Entry.mark := by
  simp only [row,List.mem_append,List.mem_flatMap]

def Bound.extend (b : Bound n) (ms : Events n) : Bound n := ⟨ms ++ b.fixed,b.params⟩

def Eff.Rigid (r : Eff n) (b : Bound n) :=
  ∀ ε, r.erase ε ⊆ b.row ε

def Eff.check (b : Bound n) : Eff n → Bool
  | .fixed es => es.all fun e => decide (e.mark ∈ b.fixed)
  | .var i => decide (i ∈ b.params)
  | .plus l r => check b l && check b r
  | .without ms r => check (b.extend ms) r

private def ceiling : Events n → Nat
  | [] => 0
  | m::ms => max (m.key.parent + 1) (ceiling ms)

private theorem below {ms : Events n} {o} (h : o ∈ ms) : o.key.parent < ceiling ms := by
  induction ms with
  | nil => contradiction
  | cons m ms ih =>
    rw [ceiling]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih e) (Nat.le_max_right ..)

theorem Eff.var_rigid (b : Bound n) (i : Nat) : (Eff.var i).Rigid b ↔ i ∈ b.params := by
  constructor
  · intro h
    let o : Mark n := raw ⟨ceiling b.fixed,0⟩
    let ε : Requests n := fun j => if j = i then [⟨o,[]⟩] else []
    have mem : o ∈ (Eff.var i).erase ε := by simp [erase,read,ε]
    rcases (b.member ..).mp (h ε mem) with bad|⟨j,m,e⟩
    · exact False.elim (Nat.lt_irrefl _ (below bad : ceiling b.fixed < ceiling b.fixed))
    · by_cases eq : j = i
      · exact eq ▸ m
      · simp [ε,eq] at e
  · intro h ε _ m
    exact (b.member ..).mpr (.inr ⟨i,h,m⟩)

theorem Eff.check_exact (r : Eff n) (b) : r.check b = true ↔ r.Rigid b := by
  induction r generalizing b with
  | fixed es =>
    simp only [check,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h ε o mem
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
      exact List.mem_append_left _ (h _ m)
    · intro h e m
      have hit := (b.member ..).mp (h (fun _ => []) (List.mem_map.mpr ⟨e,m,rfl⟩))
      simpa using hit
  | var i => simp only [check,decide_eq_true_eq,var_rigid]
  | plus l r il ir =>
    rw [check,Bool.and_eq_true,il,ir]
    simp only [Rigid,erase_plus]
    constructor
    · rintro ⟨l,r⟩ ε _ h
      exact (List.mem_append.mp h).elim (fun h => l ε h) (fun h => r ε h)
    · exact fun h => ⟨fun ε _ m => h ε (List.mem_append_left _ m),
        fun ε _ m => h ε (List.mem_append_right _ m)⟩
  | without ms r ih =>
    rw [check,ih]
    have erase_mask (ε : Requests n) :
        (without ms r).erase ε = (r.erase ε).filter fun o => decide (o ∉ ms) := by
      simp [erase,read,List.filter_map,Function.comp_def]
    simp only [Rigid,erase_mask,Bound.row,Bound.extend,List.append_assoc]
    constructor
    · intro h ε o mem
      obtain ⟨m,no⟩ := List.mem_filter.mp mem
      exact (List.mem_append.mp (h ε m)).resolve_left (of_decide_eq_true no)
    · intro h ε o mem
      by_cases yes : o ∈ ms
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (h ε (List.mem_filter.mpr ⟨mem,decide_eq_true yes⟩))

def Plan.field (p : Plan n) (θ : Values) (d : Domain) (b : Bound n) :=
  p.tests.all (Test.check θ) && ((p.out.vals.read θ).all fun v => decide (v ∈ d)) &&
    p.out.row.check b

/-- Rigid construction against the declared result domain and effects.
    Value parameters and captures stay fixed across row instantiations. -/
theorem field_exact (x : Term n) (Γ : Frame n) (θ d b) :
    (plan x Γ).field θ d b = true ↔
      ∀ ε, x.Admits (Γ.read ⟨θ,ε⟩) ⟨d,b.row ε⟩ := by
  generalize h : plan x Γ = p
  have eq (ε) := specialize x Γ (Assignment.mk θ ε)
  simp only [Term.Admits,← Term.exact,← eq,h,Plan.close]
  by_cases t : p.tests.all (Test.check θ) = true
  · simp only [t,ite_true,Option.some.injEq,exists_eq_left',Summary.Below,Result.read,
      Plan.field,Bool.and_eq_true,true_and,List.all_eq_true,decide_eq_true_eq,Eff.check_exact]
    constructor
    · exact fun ⟨vals,rows⟩ ε => ⟨vals,fun _ m => rows ε m⟩
    · intro ok
      exact ⟨(ok (fun _ => [])).1,fun ε _ => (ok ε).2 _⟩
  · apply iff_of_false
    · simp [Plan.field,t]
    · intro ok
      simpa [t] using ok (fun _ => [])

end Fresh.Effect.Branch.Open
