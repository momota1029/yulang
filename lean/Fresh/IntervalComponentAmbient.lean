import Fresh.IntervalComponentOrder

/-! A component table carries all constraints on the ambient assignment.
    An unused declaration need not add an equation for its offered type.
    Retain the captures and hide every other slot of the table. -/
namespace Fresh.Interval.Scc
open LetPoly (Formula outer inner weave move)

def restrictSlots (cs : List Nat) :=
  weave (fun i => if i ∈ cs then outer i else inner (outer i)) (inner ∘ inner)

def restrict (cs : List Nat) (q : Formula) : Formula :=
  ⟨q.clauses.map (move (restrictSlots cs))⟩

theorem restrict_exact (cs q d ρ) :
    (restrict cs q).Sat d ρ ↔ ∃ σ : Named.Env, (∀ i ∈ cs, σ i = ρ i) ∧ q.Sat d σ := by
  let read := fun τ : Named.Env => weave ρ τ ∘ restrictSlots cs
  have cap (τ : Named.Env) (i) (m : i ∈ cs) : read τ (outer i) = ρ i := by
    simp [read,restrictSlots,m]
  rw [Formula.Sat]
  simp only [restrict,LetPoly.move_exact]
  constructor
  · rintro ⟨τ,h⟩
    refine ⟨read τ ∘ outer,cap τ,read τ ∘ inner,?_⟩
    rw [LetPoly.unpack]
    exact h
  · rintro ⟨σ,agree,τ,h⟩
    have eq : read (weave σ τ) = weave σ τ := by
      apply LetPoly.slots
      · intro i
        by_cases m : i ∈ cs
        · rw [cap _ i m,LetPoly.weave_outer,agree i m]
        · simp [read,restrictSlots,m]
      · intro i
        simp [read,restrictSlots]
    refine ⟨weave σ τ,?_⟩
    change Center.Satisfies d q.clauses (read (weave σ τ))
    rw [eq]; exact h

theorem hide_project (cs ty q d ρ) :
    (project cs ty q).hide.Sat d ρ ↔ (restrict cs q).Sat d ρ := by
  rw [Formula.hide_exact,restrict_exact]
  change (∃ t, LetPoly.Offers (project cs ty q) d ρ t) ↔ _
  simp only [project_exact]
  exact ⟨fun ⟨_,σ,cap,s,_⟩ => ⟨σ,cap,s⟩,
    fun ⟨σ,cap,s⟩ => ⟨_,σ,cap,s,rfl⟩⟩

namespace Program

def leader : Cache → Nat → Nat
  | [], i => i
  | f :: a, i => if i ∈ f.ids then f.ids.headD 0 else leader a i

def representatives (p : Program) (a : Cache) :=
  (p.names.eraseDups.map (leader a)).eraseDups

def ambient (p : Program) (a : Cache) (i : Nat) :=
  match fetch a i with
  | some q => restrict p.captured q
  | none => LetPoly.reject

def required (p : Program) (a : Cache) :=
  conjoin ((p.representatives a).map (p.ambient a))

variable {p : Program} {a : Cache} {i j : Nat}

theorem Built.leader_eq (b : p.Built a) (hit : (fetch a i).isSome = true) :
    leader a i = (p.members i).headD 0 := by
  induction b with
  | nil => contradiction
  | @push old root _ _ _ _ ih =>
    by_cases m : i ∈ p.members root
    · simp [leader,frame,m,same_members m]
    · simp [leader,frame,m]
      rw [ih (by simpa [fetch,frame,m] using hit)]
      simp

theorem Built.fetch_same (b : p.Built a) (di : i ∈ p.names) (m : j ∈ p.members i) :
    fetch a i = fetch a j := by
  induction b with
  | nil => rfl
  | @push old root _ _ _ _ ih =>
    have iff : i ∈ p.members root ↔ j ∈ p.members root := by
      constructor
      · intro e; rw [← same_members e]; exact m
      · intro e; rw [← same_members e,same_members m]; exact self di
    by_cases e : j ∈ p.members root
    · simp [fetch,frame,e,iff.mpr e]
    · simp [fetch,frame,e,mt iff.mp e,ih]

theorem Built.leader_fetch (b : p.Built a) (di : i ∈ p.names) :
    fetch a (leader a i) = fetch a i := by
  cases hit : fetch a i with
  | none =>
    have miss (c : Cache) (e : fetch c i = none) : leader c i = i := by
      induction c with
      | nil => rfl
      | cons f c ih =>
        simp only [fetch,leader] at *
        split at e
        · contradiction
        · rename_i h; rw [ite_eq_right h]; exact ih e
    rw [miss a hit,hit]
  | some q =>
    have m : (p.members i).headD 0 ∈ p.members i := by
      have mem := self di
      cases e : p.members i with
      | nil => rw [e] at mem; contradiction
      | cons => exact List.mem_cons_self
    rw [b.leader_eq (by simp [hit]),← b.fetch_same di m,hit]

theorem ambient_exact (p : Program) (a i ρ) :
    (p.ambient a i).Sat p.variance ρ ↔ (p.read a i).hide.Sat p.variance ρ := by
  unfold ambient read
  cases fetch a i with
  | none => simp [Formula.hide_exact,LetPoly.reject_exact]
  | some q => exact (hide_project _ _ _ _ _).symm

theorem Built.required_exact (b : p.Built a) (ρ) :
    (p.required a).Sat p.variance ρ ↔
      ∀ i ∈ p.names, (p.read a i).hide.Sat p.variance ρ := by
  simp only [required,conjoin_exact,List.forall_mem_map]
  simp only [representatives,List.mem_eraseDups,List.forall_mem_map]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro dec
  rw [← ambient_exact]
  unfold ambient
  rw [b.leader_fetch dec]

end Program
end Fresh.Interval.Scc
