import Yulang.GeneralDeclarativeI65I74SurfaceS2Lower576
import Yulang.GeneralDeclarativeI65I74SurfaceS1ReplayCheck574

/-! Optional validation when the input tape did not come straight from
the emitter. This does not alter the original S2 theorem or certify an
external parser. The checker recomputes the canonical tape of the
reconstructed file; it is not an authentication or meaning oracle. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Checked576
open Source576 Lower576

def checkedLower (t : Tape) : Option TypedPrefix :=
  (fileFromTape t).bind fun f =>
    if Emit574.checkSourceTape f t.callOwner t then lower t else none

theorem checkedLower_accepts_original {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (hc : CallAt f q c) (ht : ExactTape f q c t) :
    checkedLower t = lower t := by
  have h : Emit574.checkSourceTape f t.callOwner t = true := by
    rw [ht.actualCall.1]
    exact (Emit574.check_source_tape_exact f q t).mpr ⟨c,sc,hc,ht⟩
  simp only [checkedLower,fileFromTape_exact ht,Option.bind_some,h,ite_true]

/-- Exactness for arbitrary candidate tapes: all original S2 output
clauses are retained, and acceptance has an actual in-scope source
and genuine S1 readback at the same call address. -/
theorem checkedLower_exact (t : Tape) (p : TypedPrefix) :
    checkedLower t = some p ↔
      ∃ f c, SyntaxScope f ∧ CallAt f t.callOwner c ∧ ExactTape f t.callOwner c t ∧
        lower t = some p ∧ ExactPrefix f t.callOwner c t p := by
  constructor
  · intro h
    unfold checkedLower at h
    cases observed : fileFromTape t with
    | none => simp [observed] at h
    | some f =>
      cases decision : Emit574.checkSourceTape f t.callOwner t with
      | false => simp [observed,decision] at h
      | true =>
        have hLower : lower t = some p := by simpa [observed,decision] using h
        obtain ⟨c,sc,hc,ht⟩ := (Emit574.check_source_tape_exact f t.callOwner t).mp decision
        obtain ⟨a,ha,exactness⟩ := lower_of_exact_source sc hc ht
        have same : a = p := Option.some.inj (ha.symm.trans hLower)
        exact ⟨f,c,sc,hc,ht,hLower,same ▸ exactness⟩
  · rintro ⟨f,c,sc,hc,ht,hl,_⟩
    exact (checkedLower_accepts_original sc hc ht).trans hl

theorem checkedLower_no_original_iff_none (t : Tape) :
    checkedLower t = none ↔
      ¬ ∃ f c, SyntaxScope f ∧ CallAt f t.callOwner c ∧ ExactTape f t.callOwner c t := by
  constructor
  · intro h ⟨f,c,sc,hc,ht⟩
    obtain ⟨p,hl,_⟩ := lower_of_exact_source sc hc ht
    have ok := (checkedLower_accepts_original sc hc ht).trans hl
    rw [h] at ok
    contradiction
  · intro h
    cases v : checkedLower t with
    | none => rfl
    | some p =>
      obtain ⟨f,c,sc,hc,ht,_,_⟩ := (checkedLower_exact t p).mp v
      exact False.elim (h ⟨f,c,sc,hc,ht⟩)

/-- Recomputing the actual original tape rejects erasing a genuine link,
even though the byte and statement readers themselves still succeed. -/
theorem checkedLower_rejects_erased_actual_links
    {f : File} {q : Nat} {c : Call} {t : Tape} {a : Link}
    (ht : ExactTape f q c t) (ha : OriginalLink f a) :
    checkedLower {t with links := []} = none := by
  let u := {t with links := []}
  have source : fileFromTape u = some f := by
    change fileFromTape t = some f
    exact fileFromTape_exact ht
  have test : Emit574.checkSourceTape f q u = false :=
    Emit574.check_source_tape_rejects (fun _ _ ex =>
      List.not_mem_nil ((ex.allLinks a).mpr ha))
  change checkedLower u = none
  have hq : u.callOwner = q := ht.actualCall.1
  simp only [checkedLower,source,Option.bind_some,hq,test,Bool.false_eq_true,ite_false]

/-- A stale address pointing at a non-call cannot be certified, even if
all bytes and statements are the same genuine ones. -/
theorem checkedLower_rejects_moved_to_non_call
    {f : File} {q j : Nat} {c : Call} {t : Tape}
    (ht : ExactTape f q c t) (hj : ∀ d, ¬ CallAt f j d) :
    checkedLower {t with callOwner := j} = none := by
  let u := {t with callOwner := j}
  have source : fileFromTape u = some f := by
    change fileFromTape t = some f
    exact fileFromTape_exact ht
  have test : Emit574.checkSourceTape f j u = false :=
    Emit574.check_source_tape_rejects (fun d h _ => hj d h)
  change checkedLower u = none
  have hq : u.callOwner = j := rfl
  simp only [checkedLower,source,Option.bind_some,hq,test,Bool.false_eq_true,ite_false]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Checked576
