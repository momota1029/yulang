import Yulang.GeneralDeclarativeI65I74G11ReadUseExact525

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (B6MixedRhs401 MixedRhs401 MixedArg401 MixedArgs401)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWitnessConstructorModes357 (Use Mode)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals (effectiveParameter childContext)
open GeneralDeclarativeWitnessSparseIntervals357 (names)

mutual
  def sourceSize525 : Pattern → Nat
    | .var _ => 1
    | .app _ ps => sourceSizes525 ps + 1
    | .record _ a b => sourceSize525 a + sourceSize525 b + 1
    | .variant _ p => sourceSize525 p + 1
    | .join a b => sourceSize525 a + sourceSize525 b + 1
  def sourceSizes525 : List Pattern → Nat
    | [] => 1
    | a::as => sourceSize525 a + sourceSizes525 as + 1
end

private theorem unfold_app_with_original_use525
    {s : GeneralDeclarativeI65.State} {n : Nat} {c : Bool} {ps : List Pattern}
    (u : Use s.current.environment n ps.length) (fuel : Nat) :
    compileRhsPlan525 s (fuel+1) c (.app n ps) =
      (match m : u.mode with
        | .primitive op => readPrimitivePlan525 n (compileRhsPlan525 s fuel c) ps u op m
        | .invariant | .declared _ =>
          match exact : names u.mode ps.length with
          | none => none
          | some params =>
            if table : s.modes[n]? = some params then
              (compileArgsPlan525 s fuel c params ps).map (.declaredApp n u exact table)
            else none) := by
  rw [compileRhsPlan525,typed_constructor_use_replays_exact_original_arity_modes_and_catalogue525 u]
  rfl

private theorem source_primitive_application_compiles525
    {s : GeneralDeclarativeI65.State} {n : Nat} {c : Bool} {ps : List Pattern}
    (u : Use s.current.environment n ps.length) (fuel : Nat)
    (op : GeneralCandidateInspection.Primitive) (how : u.mode = .primitive op) :
    compileRhsPlan525 s (fuel+1) c (.app n ps) =
      readPrimitivePlan525 n (compileRhsPlan525 s fuel c) ps u op how := by
  rw [unfold_app_with_original_use525 u fuel]
  split
  · rename_i other seen
    cases Mode.primitive.inj (seen.symm.trans how)
    rfl
  · rename_i miss
    cases miss.symm.trans how
  · rename_i pars miss
    cases miss.symm.trans how

theorem declared_application_compiles_from_the_same_packet_free_argument_plan525
    {s : GeneralDeclarativeI65.State} {n : Nat} {c : Bool} {ps : List Pattern}
    {params : List Parameter} (u : Use s.current.environment n ps.length)
    (layout : names u.mode ps.length = some params) (table : s.modes[n]? = some params)
    (a : MixedArgs401 s (fun _ _ => Unit) c params ps) (fuel : Nat)
    (done : compileArgsPlan525 s fuel c params ps = some a) :
    compileRhsPlan525 s (fuel+1) c (.app n ps) = some (.declaredApp n u layout table a) := by
  rw [unfold_app_with_original_use525 u fuel]
  split
  · rename_i op how
    simp [names,how] at layout
  all_goals
    split
    · rename_i absent
      rw [layout] at absent
      cases absent
    · rename_i actual available
      cases Option.some.inj (available.symm.trans layout)
      simp [table,done]

/-- Any independently typed tree is exactly the one produced by
compilation once the syntax-derived fuel bound is supplied. -/
theorem every_original_typed_B6_annotation_compiles_from_its_own_syntax525
    {s : GeneralDeclarativeI65.State} {c : Bool} {p : Pattern} (tree : B6MixedRhs401 s c p) :
    ∀ fuel, 2 * sourceSize525 p + 1 ≤ fuel → compileRhsPlan525 s fuel c p = some tree := by
  refine MixedRhs401.rec
    (motive_1 := fun c p t => ∀ fuel, 2 * sourceSize525 p + 1 ≤ fuel → compileRhsPlan525 s fuel c p = some t)
    (motive_2 := fun c par p t => ∀ fuel, 2 * sourceSize525 p + 2 ≤ fuel → compileArgPlan525 s fuel c par p = some t)
    (motive_3 := fun c pars ps t => ∀ fuel, 2 * sourceSizes525 ps + 1 ≤ fuel → compileArgsPlan525 s fuel c pars ps = some t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tree
  · intro c n mark fuel enough
    cases mark
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  · intro c a b l x y ihx ihy fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSize525] at enough
      simp [compileRhsPlan525,ihx fuel (by omega),ihy fuel (by omega)]
  · intro c p tag t ih fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSize525] at enough
      simp [compileRhsPlan525,ih fuel (by omega)]
  · intro c a b x y ihx ihy fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSize525] at enough
      simp [compileRhsPlan525,ihx fuel (by omega),ihy fuel (by omega)]
  · intro ps c pars n use layout table args ih fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSize525] at enough
      exact declared_application_compiles_from_the_same_packet_free_argument_plan525
        use layout table args fuel (ih fuel (by omega))
  · intro c n base use how fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [source_primitive_application_compiles525 use fuel _ how]
      rfl
  · intro c n use how fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [source_primitive_application_compiles525 use fuel _ how]
      rfl
  · intro c n use how fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [source_primitive_application_compiles525 use fuel _ how]
      rfl
  · intro c a b n use how x y ihx ihy fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSize525,sourceSizes525] at enough
      rw [source_primitive_application_compiles525 use fuel _ how]
      simp [readPrimitivePlan525,ihx fuel (by omega),ihy fuel (by omega)]
  · intro par c n kind variance token fuel enough
    cases token
    cases fuel with
    | zero => omega
    | succ fuel => simp [compileArgPlan525,kind,variance]
  · intro par c n kind variance token fuel enough
    cases token
    cases fuel with
    | zero => omega
    | succ fuel => simp [compileArgPlan525,kind,variance]
  · intro par c n kind variance token fuel enough
    cases token
    cases fuel with
    | zero => omega
    | succ fuel => simp [compileArgPlan525,kind,variance]
  · intro par c n kind variance token fuel enough
    cases token
    cases fuel with
    | zero => omega
    | succ fuel => simp [compileArgPlan525,kind,variance]
  · intro p c par kind compound value ih fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have h := ih fuel (by omega)
      cases p with
      | var n => exact (compound n rfl).elim
      | app n ps => simp [compileArgPlan525,kind,h]
      | record l a b => simp [compileArgPlan525,kind,h]
      | variant l p => simp [compileArgPlan525,kind,h]
      | join a b => simp [compileArgPlan525,kind,h]
  · intro c fuel enough
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  · intro c par a pars b x y ihx ihy fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [sourceSizes525] at enough
      simp [compileArgsPlan525,ihx fuel (by omega),ihy fuel (by omega)]

def compilePresentB6Plan525 (s : GeneralDeclarativeI65.State) (c : Bool) (p : Pattern) :
    Option (B6MixedRhs401 s c p) :=
  compileRhsPlan525 s (2 * sourceSize525 p + 1) c p

theorem original_type_annotation_exists_iff_canonical_source_compiler_returns525
    (s : GeneralDeclarativeI65.State) (c : Bool) (p : Pattern) :
    (compilePresentB6Plan525 s c p).isSome = true ↔ Nonempty (B6MixedRhs401 s c p) := by
  constructor
  · intro h; exact ⟨(compilePresentB6Plan525 s c p).get h⟩
  · rintro ⟨plan⟩
    simp [compilePresentB6Plan525,every_original_typed_B6_annotation_compiles_from_its_own_syntax525 plan _ (Nat.le_refl _)]

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
