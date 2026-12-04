import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Obligations620

/-! All siblings use the one frozen ground input. This lemma is only
about interpreting their output equations *after* selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118

theorem read_value_is_source_value (xs : List (String × String)) (t : TypePiece) (v : String) :
    readValue xs t = some v ↔ SourceValue (fun n => (xs.find? (fun x => x.1 == n)).map Prod.snd) t v := by
  cases t <;> simp [readValue,SourceValue]

private theorem captures_respect_common_source {env : String → Option String}
    {w : Where} {v : String} (h : SourceValue env w.expected v) :
    ∀ p ∈ captured w v, env p.1 = some p.2 := by
  cases k : w.expected with
  | named n => simp [captured,k]
  | outVar n =>
    intro p hp
    have he : p = (n,v) := by simpa [captured,k] using hp
    subst p
    simpa [SourceValue,k] using h

private theorem a_found_binding_has_its_common_value {xs : List (String × String)}
    {env : String → Option String} (h : ∀ p ∈ xs, env p.1 = some p.2)
    {n : String} (seen : ∃ p ∈ xs, p.1 = n) :
    (xs.find? (fun p => p.1 == n)).map Prod.snd = env n := by
  cases found : xs.find? (fun p => p.1 == n) with
  | none =>
    obtain ⟨p,mem,key⟩ := seen
    have miss := List.find?_eq_none.mp found p mem
    simp [key] at miss
  | some p =>
    have test := List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    have key : p.1 = n := beq_iff_eq.mp test
    simp [←key,h p mem]

private theorem matching_capture_is_present {xs : List (String × String)}
    {l r : Where} {lv rv : String} {n : String}
    (same : xs = captured l lv ++ captured r rv)
    (used : l.expected = .outVar n ∨ r.expected = .outVar n) :
    ∃ p ∈ xs, p.1 = n := by
  subst xs
  rcases used with le | re
  · exact ⟨(n,lv),by simp [captured,le],rfl⟩
  · exact ⟨(n,rv),by simp [captured,re],rfl⟩

theorem selecting_both_sibling_outputs_realizes_the_common_environment
    {env : String → Option String} {l r : Where} {lv rv : String} {t : TypePiece} {v : String}
    (holds : SiblingMeaning env l r lv rv) (hv : SourceValue env t v)
    (bound : ∀ n, t = .outVar n → l.expected = .outVar n ∨ r.expected = .outVar n) :
    let xs := captured l lv ++ captured r rv
    readValue xs l.expected = some lv ∧
    readValue xs r.expected = some rv ∧
    readValue xs t = some v := by
  intro xs
  have every : ∀ p ∈ xs, env p.1 = some p.2 := by
    intro p pm
    rcases List.mem_append.mp pm with hm | hm
    · exact captures_respect_common_source holds.1 p hm
    · exact captures_respect_common_source holds.2 p hm
  have agree (z : TypePiece) (u : String) (val : SourceValue env z u)
      (hb : ∀ n, z = .outVar n → l.expected = .outVar n ∨ r.expected = .outVar n) :
      readValue xs z = some u := by
    cases h : z with
    | named m => simpa [readValue,h,SourceValue] using congrArg some (show m = u from by simpa [h,SourceValue] using val)
    | outVar n =>
      have occurs := matching_capture_is_present (xs := xs) (lv := lv) (rv := rv) rfl (hb n h)
      rw [readValue,a_found_binding_has_its_common_value every occurs]
      simpa [h,SourceValue] using val
  exact ⟨agree l.expected lv holds.1 (fun _ eq => Or.inl eq),
    agree r.expected rv holds.2 (fun _ eq => Or.inr eq),agree t v hv bound⟩

theorem reverse_siblings_preserve_the_resolved_output
    {env : String → Option String} {l r : Where} {lv rv : String} {t : TypePiece} {v : String}
    (holds : SiblingMeaning env l r lv rv) (hv : SourceValue env t v)
    (bound : ∀ n, t = .outVar n → l.expected = .outVar n ∨ r.expected = .outVar n) :
    readValue (captured l lv ++ captured r rv) t = some v ∧
    readValue (captured r rv ++ captured l lv) t = some v := by
  exact ⟨(selecting_both_sibling_outputs_realizes_the_common_environment holds hv bound).2.2,
    (selecting_both_sibling_outputs_realizes_the_common_environment
      ((sibling_meaning_is_order_independent ..).mp holds) hv (fun n h => (bound n h).symm)).2.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
