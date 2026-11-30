import Yulang.GeneralDeclarativeI65I74G14SameModel528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (Origin)
open CommonRecursiveNominalIntervals (Endpoint)

def changeNativeSyntax528 (m : Model) (native : Nat → Option (Endpoint Nat)) : Model :=
  {m with nativeSyntax := native}

theorem neither_projection_interval_nor_fixed_target_output_depends_on_native_syntax528
    {s q f i} (o : @OriginalProjection528 s q f i) (m : Model)
    (native : Nat → Option (Endpoint Nat)) (v : CommonNominalFullCarrier.Ty) :
    readActualProjection528 o.wire (changeNativeSyntax528 m native) =
      readActualProjection528 o.wire m ∧
    (BoundAtOriginalEndpoints528 o (changeNativeSyntax528 m native) v ↔
      BoundAtOriginalEndpoints528 o m v) ∧
    (RetainedProjectionMeans528 o.wire (changeNativeSyntax528 m native) ↔
      RetainedProjectionMeans528 o.wire m) := by
  refine ⟨rfl,?_,Iff.rfl⟩
  unfold BoundAtOriginalEndpoints528
  cases o.lane <;> rfl

theorem changing_only_native_syntax_preserves_old_and_projected_fits_exactly_when_authored_reads_still_agree528
    (p : FullProblem) (rows : List ProjectionWire528) (m : Model)
    (native : Nat → Option (Endpoint Nat)) (fit : FitsWithProjections528 p rows m) :
    FitsWithProjections528 p rows (changeNativeSyntax528 m native) ↔
      ∀ a : Origin, a ∈ p.state.base.core.origins → native a.slot = some a.endpoint := by
  constructor
  · exact fun h => h.1.1.2
  · intro agrees
    refine ⟨⟨⟨fit.1.1.1,agrees⟩,?_⟩,?_⟩
    · intro eq prior
      exact fit.1.2 eq prior
    · intro w prior
      exact fit.2 w prior

theorem writing_any_unattested_center_literal_cannot_change_the_old_B6_or_projected_model_fit528
    (p : FullProblem) (rows : List ProjectionWire528) (m : Model)
    (center : Nat) (new : Option (Endpoint Nat))
    (free : ∀ a : Origin, a ∈ p.state.base.core.origins → a.slot ≠ center) :
    FitsWithProjections528 p rows
        (changeNativeSyntax528 m (fun n => if n=center then new else m.nativeSyntax n)) ↔
      FitsWithProjections528 p rows m := by
  constructor
  · intro after
    refine ⟨⟨⟨after.1.1.1,?_⟩,?_⟩,?_⟩
    · intro a old
      have read := after.1.1.2 a old
      change (if a.slot=center then new else m.nativeSyntax a.slot) = some a.endpoint at read
      simpa [free a old] using read
    · intro eq prior
      exact after.1.2 eq prior
    · intro w prior
      exact after.2 w prior
  · intro fit
    apply (changing_only_native_syntax_preserves_old_and_projected_fits_exactly_when_authored_reads_still_agree528
      p rows m _ fit).mpr
    intro a old
    simp [free a old,fit.1.1.2 a old]

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
