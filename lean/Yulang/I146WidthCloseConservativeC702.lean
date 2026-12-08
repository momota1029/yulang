import Yulang.I146RecordWidthRenamingC702

/-! Width discharge preserves prior successful lexical closing
literally: the emitted computation, fresh formal and frame do not
change. Only tail-width tests already proved universally true move
out of the need list. -/
namespace Yulang.I146.C702.Records

open Yulang.I145.C697.Emitter

def trimBounds (b : Bounds n) : Bounds n :=
  {b with pass := b.pass.filter (fun g => !earlyWidth g)}

def updatedCollect (k : Name n) (a : Bounds n) (need : Need n) : Option (Bounds n) :=
  if earlyWidth need then some (trimBounds a) else collect k (trimBounds a) need

theorem one_previously_successful_collect_is_conservative (k : Name n) (a b : Bounds n) (q : Need n)
    (ran : collect k a q = some b) :
    updatedCollect k a q = some (trimBounds b) := by
  unfold collect at ran
  split at ran
  · rename_i trivialNeed
    obtain rfl := Option.some.inj ran.symm
    unfold updatedCollect
    split
    · rfl
    · simp only [collect,trivialNeed,ite_true]
  · rename_i nontrivial
    split at ran
    · rename_i absent
      obtain rfl := Option.some.inj ran.symm
      unfold updatedCollect
      by_cases width : earlyWidth q = true
      · simp [width,trimBounds,List.filter_append]
      · simp only [width,collect,nontrivial,absent,ite_true,trimBounds,List.filter_append]
        have keep : earlyWidth q = false := Bool.eq_false_iff.mpr width
        simp [keep]
    · rename_i owned
      split at ran
      · split at ran
        · obtain rfl := Option.some.inj ran.symm
          simp only [updatedCollect,earlyWidth,Bool.false_eq_true,ite_false,collect,nontrivial,owned]
          split
          · rfl
          · contradiction
        · cases ran
      · split at ran
        · obtain rfl := Option.some.inj ran.symm
          simp only [updatedCollect,earlyWidth,Bool.false_eq_true,ite_false,collect,nontrivial,owned]
          split
          · rfl
          · contradiction
        · cases ran
      · cases ran

theorem filter_then_collect_keeps_prior_bounds_and_the_filtered_pass_list
    (k : Name n) (gs : List (Need n)) (a b : Bounds n)
    (ran : gs.foldlM (collect k) a = some b) :
    (gs.filter (fun q => !earlyWidth q)).foldlM (collect k) (trimBounds a) =
      some (trimBounds b) := by
  induction gs generalizing a with
  | nil =>
    obtain rfl := Option.some.inj ran.symm
    rfl
  | cons g rest ih =>
    cases issued : collect k a g with
    | none => simp [List.foldlM_cons,issued] at ran
    | some next =>
      simp only [List.foldlM_cons,issued] at ran
      have old := one_previously_successful_collect_is_conservative k a next g issued
      by_cases mark : earlyWidth g = true
      · simp only [updatedCollect,mark,ite_true,Option.some.injEq] at old
        simp only [List.filter_cons,mark,Bool.not_true,Bool.false_eq_true,ite_false,old]
        exact ih next ran
      · have keep : earlyWidth g = false := Bool.eq_false_iff.mpr mark
        simp only [updatedCollect,keep,Bool.false_eq_true,ite_false] at old
        simp only [List.filter_cons,keep,Bool.not_false,ite_true,List.foldlM_cons,old]
        exact ih next ran

theorem preclose_width_discharge_preserves_every_old_success
    (k : Name n) (body answer : Step n) (old : makeLambda k body = some answer) :
    afterWidth k body = some (trimWidth answer) := by
  cases gr : body.needs.foldlM (collect k) {} with
  | none => simp [makeLambda,gr] at old
  | some saved =>
    have same := filter_then_collect_keeps_prior_bounds_and_the_filtered_pass_list k body.needs {} saved gr
    unfold afterWidth makeLambda
    change (do
      let found ← (body.needs.filter (fun q => !earlyWidth q)).foldlM (collect k) (trimBounds {})
      _) = _
    rw [same]
    simp only [makeLambda,gr,bind,Option.bind_some,Option.pure_def,Option.some.injEq] at old
    subst answer
    rfl

end Yulang.I146.C702.Records
