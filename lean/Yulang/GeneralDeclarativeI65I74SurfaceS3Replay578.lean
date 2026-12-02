import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578
import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Replay578
open Boundary577 Seed577 SurfaceA1Goal570.Positive Third575 MethodRivals573

/-- Concrete execution computes the declaration ordinal, source and original
body independently of any candidate side result. -/
def bodySummary (out : Stage) : List (Nat × Nat × String × Bool) :=
  out.registry.map fun r => (r.source,r.declaration.id,r.rhs.value,r.certified)

def equationSummary (out : Stage) : List (Nat × EquationTag) :=
  out.equationSeeds.map fun r => (r.ordinal,r.tag)

def viaTape (f : File) (q : Nat) : Option Stage :=
  (Emit574.emit f q).bind Lower578.lower

def afterOriginalRead (f : File) (q : Nat) (c : Call) : Option Stage := do
  let a ← Items576.itemOrigin f q c
  let rows ← Registry578.rowsOf f
  pure (Shell578.stage f q c (Lower576.fromOrigin f q c a) rows)

theorem actual_tape_computation_formula (f : File) (q : Nat) (c : Call)
    (sc : SyntaxScope f) (hc : CallAt f q c) :
    viaTape f q = afterOriginalRead f q c := by
  let t := Emit574.emittedTape f q
  have ht : ExactTape f q c t := Emit574.executable_tape_has_every_original_field sc hc
  have he : Emit574.emit f q = some t := rfl
  have reread := ht.actualCall.2
  cases hit : t.atStatement t.callOwner with
  | none => simp [hit] at reread
  | some s =>
    have v : s.value = .invocation c := by
      simpa only [hit,Option.map_some,Option.some.injEq] using reread
    have hitq : t.atStatement q = some s := by simpa only [ht.actualCall.1] using hit
    obtain ⟨a,ha,_⟩ := Items576.itemOrigin_exact sc hc
    simp [viaTape,he,Lower578.lower,Source576.fileFromTape_exact ht,ht.actualCall.1,hitq,v,
      Coherence576.lower_exact_tape_read_formula ht,afterOriginalRead,ha]

theorem seed_computes_the_four_actual_certified_rows :
    (viaTape seedFile 10).map bodySummary =
      some [(3,19,"seed",true),(4,20,"stone",true),(6,22,"pack",true),(8,24,"kept",true)] := by
  rw [actual_tape_computation_formula _ _ _ seed_scope seed_call]
  decide +kernel

theorem seed_computes_the_exact_original_where_and_equation_order :
    (viaTape seedFile 10).map (fun s => (s.whereSeeds,equationSummary s,s.intervals)) =
      some ([⟨2,6,⟨269,287⟩,2,22⟩],[(0,.receiver),(1,.enumItem 0),(2,.recursiveRhs 9)],[(37,36)]) := by
  rw [actual_tape_computation_formula _ _ _ seed_scope seed_call]
  decide +kernel

theorem same_head_does_not_collapse_at_execution :
    (viaTape duplicateFile 11).map (fun s => ((bodySummary s).length,
        (bodySummary s)[0]?.map (fun x => (x.1,x.2.1,x.2.2.1)),
        (bodySummary s)[4]?.map (fun x => (x.1,x.2.1,x.2.2.1)))) =
      some (5,some (3,19,"seed"),some (9,25,"shadow")) := by
  rw [actual_tape_computation_formula _ _ _ duplicate_written_head_is_in_actual_scope.1
    duplicate_written_head_is_in_actual_scope.2.1]
  first | rfl | decide +kernel

theorem exact_result_on_all_five_actual_inputs :
    AtActualInput Lower578.lower seedFile 10 seedCall ∧
    AtActualInput Lower578.lower captureFile 10 captureCall ∧
    AtActualInput Lower578.lower thirdFile 10 thirdCall ∧
    AtActualInput Lower578.lower fileWithTwoMethodRoles 11 actualCall ∧
    AtActualInput Lower578.lower duplicateFile 11 shiftedCall := by
  -- Use the executable witness itself, not an unknown existential program.
  have run : ∀ f q c, SyntaxScope f → CallAt f q c → AtActualInput Lower578.lower f q c := by
    intro f q c sc hc
    let t := Emit574.emittedTape f q
    have ht := Emit574.executable_tape_has_every_original_field sc hc
    obtain ⟨p,s,hp,ep,hs,es⟩ := Lower578.exact_lower_of_source sc hc ht
    exact ⟨t,p,s,rfl,ht,hp,ep,hs,es⟩
  exact ⟨run _ _ _ seed_scope seed_call,run _ _ _ capture_scope capture_call,
    run _ _ _ third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2,
    run _ _ _ both_written_roles_are_in_scope_before_selection.1 both_written_roles_are_in_scope_before_selection.2.1,
    run _ _ _ duplicate_written_head_is_in_actual_scope.1 duplicate_written_head_is_in_actual_scope.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Replay578
