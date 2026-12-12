import Fresh.EffectCaseFlag

/-! The checker keeps occurrences during inference. Its public
    summary compares unions and rows by membership, so repeated
    occurrences and multiple arms with one tag share one entry. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

namespace Summary
variable (s : Summary n)

def compact : Summary n := ⟨s.vals.eraseDups,s.row.eraseDups⟩

def tags := (s.vals.filterMap tag).eraseDups

def payloads (name : String) : Domain :=
  (s.vals.filterMap fun v => match v with
    | .tag k x => if name = k then some x else none
    | _ => none).eraseDups

theorem payloads_exact (name x) : x ∈ s.payloads name ↔ Data.tag name x ∈ s.vals := by
  simp only [payloads,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨p,m,h⟩
    cases p with
    | tag k y =>
      by_cases e : name = k
      · subst k
        simp only [ite_true,Option.some.injEq] at h
        exact h ▸ m
      · simp [e] at h
    | _ => contradiction
  · intro mem
    exact ⟨_,mem,ite_eq_left rfl⟩

theorem tags_exact (name) : name ∈ s.tags ↔ ∃ x, x ∈ s.payloads name := by
  simp only [tags,List.mem_eraseDups,List.mem_filterMap,payloads_exact]
  constructor
  · rintro ⟨p,m,h⟩
    cases p with
    | tag k y => cases h; exact ⟨y,m⟩
    | _ => contradiction
  · rintro ⟨x,m⟩; exact ⟨_,m,rfl⟩

def Below (u : Summary n) := (∀ p ∈ s.vals, p ∈ u.vals) ∧ (∀ o ∈ s.row, o ∈ u.row)

def check (u : Summary n) :=
  (s.vals.all fun p => decide (p ∈ u.vals)) && (s.row.all fun o => decide (o ∈ u.row))

theorem check_exact (u) : s.check u = true ↔ s.Below u := by
  simp [check,Below]

theorem compact_exact (u) : s.compact.Below u ↔ s.Below u := by
  simp only [Below,compact,List.mem_eraseDups]

theorem OK.weaken {t : Run n} {a b : Summary n} (ok : a.OK t) (incl : a.Below b) : b.OK t :=
  Trace.Fits.mono ok incl.2 (fun _ ⟨_,e,m⟩ => ⟨_,e,incl.1 _ m⟩)

end Summary

namespace Term
variable (x : Term n)

def summarize (Γ : Ctx n) := (x.infer Γ).map Summary.compact

def Admits (Γ : Ctx n) (u : Summary n) := ∃ s, x.Typing Γ s ∧ s.Below u

theorem principal (Γ u) :
    (∃ s, x.summarize Γ = some s ∧ s.check u = true) ↔ x.Admits Γ u := by
  simp only [summarize,Option.map_eq_some_iff,Summary.check_exact,Admits,← x.exact]
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,ok⟩
    exact ⟨s,h,(s.compact_exact ..).mp ok⟩
  · rintro ⟨s,h,ok⟩
    exact ⟨_,⟨s,h,rfl⟩,(s.compact_exact ..).mpr ok⟩

theorem summarized {Γ s σ} (ok : x.summarize Γ = some s) (valid : Valid Γ σ) :
    s.OK (x.run σ) := by
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  apply (x.safety ((x.exact ..).mp h) valid).weaken
  simp [Summary.Below,Summary.compact]

theorem accepts_safe {Γ s σ} (ok : x.Admits Γ s) (valid : Valid Γ σ) :
    s.OK (x.run σ) := by
  obtain ⟨_,ty,le⟩ := ok
  exact (x.safety ty valid).weaken le

end Term
end Fresh.Effect.Branch
