import Yulang.GeneralDeclarativeI65I74SurfaceS3Shell578
import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576

/-! Original lexical data and S2's ordinary prefix are both read from
the same S1 tape. The result is the static C577 stage, not the dynamic
C561 source stage or the final I-111 judgment. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Lower578

def lower (t : Tape) : Option Stage := do
  let f ← Source576.fileFromTape t
  let s ← t.atStatement t.callOwner
  match s.value with
  | .invocation c =>
    let p ← Lower576.lower t
    let rows ← Registry578.rowsOf f
    pure (Shell578.stage f t.callOwner c p rows)
  | _ => none

theorem exact_lower_of_source {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (hc : CallAt f q c) (ht : ExactTape f q c t) :
    ∃ p s, Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
      lower t = some s ∧ ExactStage f q c p s := by
  obtain ⟨a,loc,orig⟩ := Items576.itemOrigin_exact sc hc
  let p := Lower576.fromOrigin f q c a
  have hp : Lower576.lower t = some p := by
    rw [Coherence576.lower_exact_tape_read_formula ht,loc]
    rfl
  obtain ⟨rows,hr⟩ := Registry578.ordered_rows_total f sc
  let s := Shell578.stage f q c p rows
  refine ⟨p,s,hp,Lower576.original_prefix_exact sc hc ht orig,?_,
    Shell578.exact_stage sc hr rfl⟩
  have hcall := ht.actualCall.2
  cases got : t.atStatement t.callOwner with
  | none => simp [got] at hcall
  | some written =>
    have v : written.value = .invocation c := by
      simpa only [got,Option.map_some,Option.some.injEq] using hcall
    have gotq : t.atStatement q = some written := by simpa only [ht.actualCall.1] using got
    simp [lower,Source576.fileFromTape_exact ht,gotq,v,hp,hr,s,ht.actualCall.1]

/-- Close the unchanged C577 boundary with an executable producer.
No assumed exact tape, prefix, role choice, positive model, prechecked
table, or dynamic event is in the caller context. -/
theorem frozen_surface_S3_goal : SurfaceS3Goal577 := by
  refine ⟨lower,?_⟩
  intro f q c sc hc
  let t := Emit574.emittedTape f q
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc hc
  obtain ⟨p,s,hp,ep,hs,es⟩ := exact_lower_of_source sc hc ht
  exact ⟨t,p,s,rfl,ht,hp,ep,hs,es⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Lower578
