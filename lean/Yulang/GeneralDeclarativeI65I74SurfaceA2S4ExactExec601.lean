import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Execute601

/-! Exact image of the actually executed nominal solver. A finite tuple
may be tested jointly under any observationally invariant property; a
syntactic inspection walk is deliberately not assumed to be invariant. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_symm eqv_trans)

theorem joint_assignment_equivalence_symm {m n : Assignment} (h : JointSame m n) :
    JointSame n m :=
  fun i => ⟨eqv_symm (h i).1,(h i).2.symm⟩

theorem joint_assignment_equivalence_trans {a b c : Assignment}
    (x : JointSame a b) (y : JointSame b c) : JointSame a c :=
  fun i => ⟨eqv_trans (x i).1 (y i).1,(x i).2.trans (y i).2⟩

theorem actual_original_solver_joint_image_iff
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Scheme}
    (auth : S1.File596.AuthoredFile b f) (call : CallAt f q c)
    (computed : lowerOriginal b q = some s) (m : Assignment) :
    GeneralDeclarativeHead320.Models (raw s) m ↔
      ∃ param result, solveOriginal b q param = some result ∧ JointSame result m := by
  obtain ⟨t,got,dt⟩ := unchanged_scoped_S4_correlated_scheme_holds b f q c auth call
  have transfer : t = s := Option.some.inj (got.symm.trans computed)
  have data : ExactScheme f q c s := transfer ▸ dt
  constructor
  · intro fit
    obtain ⟨result,ran,same,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model data m
    exact ⟨m,result,by simp [solveOriginal,computed,ran],
      joint_assignment_equivalence_trans same (data.retraction m fit)⟩
  · rintro ⟨param,result,ran,same⟩
    obtain ⟨other,connected,e,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model data param
    have success : solveOriginal b q param = some other := by simp [solveOriginal,computed,connected]
    have sameResult : other = result := Option.some.inj (success.symm.trans ran)
    rw [sameResult] at e
    exact (the_whole_scheme_image_is_exact_with_no_residual_constraint data m).mpr
      ⟨param,joint_assignment_equivalence_trans (joint_assignment_equivalence_symm e) same⟩

theorem actual_solver_preserves_every_equivalence_invariant_joint_observation
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Scheme}
    (auth : S1.File596.AuthoredFile b f) (call : CallAt f q c)
    (computed : lowerOriginal b q = some s) (sees : Assignment → Prop)
    (invariant : ∀ {m n}, JointSame m n → sees m → sees n) :
    (∃ m, GeneralDeclarativeHead320.Models (raw s) m ∧ sees m) ↔
      ∃ param result, solveOriginal b q param = some result ∧ sees result := by
  constructor
  · rintro ⟨m,fit,observed⟩
    obtain ⟨param,result,ran,matched⟩ :=
      (actual_original_solver_joint_image_iff auth call computed m).mp fit
    exact ⟨param,result,ran,invariant (joint_assignment_equivalence_symm matched) observed⟩
  · rintro ⟨param,result,ran,observed⟩
    have refl : JointSame result result := fun i =>
      ⟨GeneralNominalCenteredHeadMatPatternSemantics.eqv_refl _,rfl⟩
    exact ⟨result,(actual_original_solver_joint_image_iff auth call computed result).mpr
      ⟨param,result,ran,refl⟩,observed⟩


/-- The ordinary solver does not assign or default presence rows;
    it copies the chosen parameter row at every coordinate. -/
theorem actual_original_solver_copies_parameter_rows
    {b : ByteArray} {q : Nat} {param result : Assignment}
    (ran : solveOriginal b q param = some result) (n : Nat) :
    (result n).2 = (param n).2 := by
  cases h : lowerOriginal b q with
  | none => simp [solveOriginal, h] at ran
  | some s =>
    have run : solveAssignment s param = some result := by simpa [solveOriginal, h] using ran
    cases hrs : solveRoster s param s.recs with
    | none => simp [solveAssignment, hrs] at run
    | some roster =>
      cases item : realSolvedItem roster s.item with
      | none => simp [solveAssignment, hrs, item] at run
      | some val =>
        simp [solveAssignment, hrs, item] at run
        subst result
        rfl


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
