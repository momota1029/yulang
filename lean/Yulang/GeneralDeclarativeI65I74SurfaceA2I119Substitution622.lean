import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def ProducedEnv (l r : Clause) (nl nr : String) : String → Option String :=
  (valueOf (assign l nl ++ assign r nr) ∘ Rhs.outVar)

theorem produced_reads_iff (l r : Clause) (nl nr : String) (t : Rhs) (n : String) :
    Reads (ProducedEnv l r nl nr) t n ↔
      valueOf (assign l nl ++ assign r nr) t = some n := by
  cases t with
  | named name => simp [Reads,valueOf,eq_comm]
  | outVar => rfl

theorem assigned_row_matches_authored (w : Clause) (name : String) (env : String → Option String)
    (good : Reads env w.expectation name) :
    ∀ p, p ∈ assign w name → env p.1 = some p.2 := by
  cases h : w.expectation with
  | named => simp [assign,h]
  | outVar v =>
    intro p hp
    have pp : p=(v,name) := by simpa [assign,h] using hp
    subst p
    simpa [Reads,h] using good

theorem find_match_of_authored (xs : List (String×String)) (env : String → Option String)
    (agrees : ∀ p, p ∈ xs → env p.1 = some p.2)
    (has : ∀ v, env v ≠ none → ∃ p ∈ xs, p.1 = v)
    (v n : String) (hv : env v = some n) :
    ((xs.find? (·.1 == v)).map Prod.snd) = some n := by
  cases hr : xs.find? (·.1 == v) with
  | none =>
    obtain ⟨p,hp,he⟩ := has v (by simp [hv])
    have bad := List.find?_eq_none.mp hr p hp
    simp [he] at bad
  | some p =>
    have hp := List.find?_some hr
    have mem := List.mem_of_find?_eq_some hr
    have val := agrees p mem
    have eq : p.1 = v := beq_iff_eq.mp hp
    have out : p.2 = n := by rw [eq,hv] at val; exact (Option.some.inj val).symm
    simp [out]

/-- The finite ordinary output substitution does not introduce any
new variable: the domain is precisely the two written output seats.
This is separate from winning the candidates or certifying their bytes. -/
theorem authored_outputs_determine_produced_read
    (l r : Clause) (nl nr : String) (t : Rhs) (n : String) (env : String → Option String)
    (hl : Reads env l.expectation nl) (hr : Reads env r.expectation nr)
    (scope : ∀ v, env v ≠ none → l.expectation = .outVar v ∨ r.expectation = .outVar v)
    (out : Reads env t n) :
    valueOf (assign l nl ++ assign r nr) t = some n := by
  cases t with
  | named name => simpa [Reads,valueOf,eq_comm] using out
  | outVar v =>
    apply find_match_of_authored _ env
    · intro p mem
      rcases List.mem_append.mp mem with mem | mem
      · exact assigned_row_matches_authored l nl env hl p mem
      · exact assigned_row_matches_authored r nr env hr p mem
    · intro k hk
      rcases scope k hk with a | b
      · exact ⟨(k,nl),by simp [assign,a],rfl⟩
      · exact ⟨(k,nr),by simp [assign,b],rfl⟩
    · exact out

theorem produced_environment_stays_at_authored_variables
    (l r : Clause) (nl nr v : String) (h : ProducedEnv l r nl nr v ≠ none) :
    l.expectation = .outVar v ∨ r.expectation = .outVar v := by
  change ((assign l nl ++ assign r nr).find? (·.1 == v)).map Prod.snd ≠ none at h
  cases hs : (assign l nl ++ assign r nr).find? (·.1 == v) with
  | none => simp [hs] at h
  | some p =>
    have ph : (p.1 == v) = true := List.find?_some (p := fun x : String × String => x.1 == v) hs
    have eq : p.1 = v := beq_iff_eq.mp ph
    have mem := List.mem_of_find?_eq_some hs
    rcases List.mem_append.mp mem with hm | hm
    · left
      cases wh : l.expectation with
      | named => simp [assign,wh] at hm
      | outVar k =>
        have hp : p=(k,nl) := by simpa [assign,wh] using hm
        subst p
        simpa using congrArg Rhs.outVar eq
    · right
      cases wh : r.expectation with
      | named => simp [assign,wh] at hm
      | outVar k =>
        have hp : p=(k,nr) := by simpa [assign,wh] using hm
        subst p
        simpa using congrArg Rhs.outVar eq

theorem authored_two_children_output_iff_produced
    (l r : Clause) (nl nr : String) (t : Rhs) (n : String) :
    (∃ env : String → Option String,
      Reads env l.expectation nl ∧ Reads env r.expectation nr ∧ Reads env t n ∧
      (∀ v, env v ≠ none → l.expectation = .outVar v ∨ r.expectation = .outVar v)) ↔
    (valueOf (assign l nl ++ assign r nr) l.expectation = some nl ∧
     valueOf (assign l nl ++ assign r nr) r.expectation = some nr ∧
     valueOf (assign l nl ++ assign r nr) t = some n) := by
  constructor
  · rintro ⟨env,hl,hr,ht,hdom⟩
    exact ⟨authored_outputs_determine_produced_read l r nl nr _ _ env hl hr hdom hl,
      authored_outputs_determine_produced_read l r nl nr _ _ env hl hr hdom hr,
      authored_outputs_determine_produced_read l r nl nr _ _ env hl hr hdom ht⟩
  · rintro ⟨hl,hr,ht⟩
    exact ⟨ProducedEnv l r nl nr,(produced_reads_iff l r nl nr _ _).mpr hl,
      (produced_reads_iff l r nl nr _ _).mpr hr,(produced_reads_iff l r nl nr _ _).mpr ht,
      produced_environment_stays_at_authored_variables l r nl nr⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
