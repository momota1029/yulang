import Yulang.GeneralDeclarativeI65I74G11CompilePlan525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeWitnessConstructorModes357 (Use SourceMode readMode readUse)
open GeneralSourceMetadataRows291 (primitives invariants)
open GeneralDeclarativeWitnessSparseVariance357 (lookup)

theorem all_three_original_source_modes_read_at_their_real_name525
    {e name mode} (origin : SourceMode e name mode) :
    readMode e name = some ⟨mode,origin⟩ := by
  cases origin with
  | primitive prim var =>
    unfold readMode
    split
    · rename_i ps yes
      cases var.symm.trans yes
    · split
      · rename_i p yes
        cases Option.some.inj (yes.symm.trans prim)
        rfl
      · rename_i no
        cases no.symm.trans prim
  | invariant inv var =>
    have prim : primitives e.source.snapshot name = none :=
      GeneralSourceMetadataRows291.exclusive e.source.snapshot.rows name inv
    unfold readMode
    split
    · rename_i ps yes
      cases var.symm.trans yes
    · split
      · rename_i p yes
        cases prim.symm.trans yes
      · simp [inv]
  | declared var prim inv =>
    exact RoutedNominalPoint456.exact_readMode_of_independent_declared456 (.declared var prim inv)

theorem typed_constructor_use_replays_exact_original_arity_modes_and_catalogue525
    {e name arity} (u : Use e name arity) :
    readUse e name arity = some u := by
  have mode := all_three_original_source_modes_read_at_their_real_name525 u.sourced
  have checks := And.intro u.declaredName (And.intro u.currentName
    (And.intro u.sameLayout (And.intro u.exactArity u.kinded)))
  unfold readUse
  split
  · split
    · rename_i written live fullW fullL
      have eqW := Option.some.inj (fullW.symm.trans u.actual)
      have eqL := Option.some.inj (fullL.symm.trans u.snapshot)
      subst written
      subst live
      cases u
      simp_all [Bind.bind,Option.bind]
    · rename_i absent
      exact (absent _ _ u.actual u.snapshot).elim
  · rename_i absent
    exact (absent u.noDefault).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
