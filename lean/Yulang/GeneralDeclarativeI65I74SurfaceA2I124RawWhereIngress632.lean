import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereIngress632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereGuards632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false

private theorem mem_from_row {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hv]
  exact List.getElem_mem hi

/-- The previously fixed source grammar and role evidence already imply at
least one ordinary input at every admitted where clause. No "successful
parse", nonempty input, or named-output receipt is added as a premise. -/
theorem raw_where_has_ordinary_input632 {bytes : ByteArray} {q : Nat} {f : Source2}
    {d : Impl2} {w : Where2} (can : CanonicalMulti bytes q f)
    (auth : RawWhereWritten f d w) : w.args ≠ [] := by
  rintro hh
  obtain ⟨⟨i,r,rr,arity,_⟩,_⟩ := auth
  have zero : r.arity = 0 := by simpa [hh] using arity.symm
  rcases rr.1 with row | ⟨arity1,_⟩
  · have lex := List.all_eq_true.mp can.2.2.1 _ (mem_from_row row)
    simp only [Row2.lex,Bool.and_eq_true] at lex
    have two : r.arity = 2 := beq_iff_eq.mp lex.1
    omega
  · omega

/-- Exactly the authored where row from a canonical and raw-source
witness round-trips through the separate first-field trial. Ordinary
arguments and the named associated equality retain separate positions. -/
theorem raw_where_trial_ingress632 {bytes : ByteArray} {q i : Nat} {f : Source2}
    {d : Impl2} {w : Where2} (can : CanonicalMulti bytes q f)
    (row : f.rows[i]? = some (Row2.impl d)) (seen : w ∈ d.wheres)
    (auth : RawWhereWritten f d w) :
    parseWhereTrial w.emit = some w := by
  have lex := List.all_eq_true.mp can.2.2.1 _ (mem_from_row row)
  simp only [Row2.lex,Bool.and_eq_true] at lex
  have each := List.all_eq_true.mp lex.1.1.2 w seen
  simp only [Bool.and_eq_true] at each
  obtain ⟨⟨roleName,argsLex⟩,namedLex⟩ := each
  exact parse_where_trial_written632 w roleName argsLex (raw_where_has_ordinary_input632 can auth) namedLex

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
