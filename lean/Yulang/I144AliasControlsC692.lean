import Yulang.I144AliasEntryC692

/-! Actual old residual versus actual symbolic forwarding-alias result.
The earlier ground Bool certificate remains a different interface. -/
namespace Yulang.I144.C692.AliasControls
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open EscapeControls (twoLets twoLetsInput)

def nestedPlan : AliasEntry.Plan twoLetsInput.table twoLetsInput.ast :=
  (AliasEntry.compile twoLetsInput.table twoLetsInput.ast).get (by rfl)

theorem actual_symbolic_nested : AliasEntry.candidate twoLets = .symbolic twoLetsInput nestedPlan := rfl

theorem actual_all_centers_principal :
    ∃ a ∈ (AliasEntry.candidate twoLets).results, ∀ v out, Typed twoLets v out ↔ a.Up v out :=
  AliasEntry.actual_principal twoLetsInput nestedPlan actual_symbolic_nested

theorem actual_inhabited_at_every_center (v : Fin 1 → Common.Ty) :
    ∃ a ∈ (AliasEntry.candidate twoLets).results, a.Up v (NestedInhabitation.result v) :=
  (AliasEntry.actual_exact twoLetsInput nestedPlan actual_symbolic_nested _ _).mp
    (NestedInhabitation.real_source_at_every_center v)

def forwardedTwiceBody : Resolved 1 :=
  .letE (.lam PolyControls.capturedRhs)
    (.letE (AliasWitness.forward 1 0) (.letE (AliasWitness.forward 1 0) (.pair (.var 1) (.var 0))))
def twiceInput : SymbolicEntry.Input 1 := ⟨PolyControls.tbl,.lam forwardedTwiceBody⟩
def twice : Program 1 1 := .family twiceInput

def twiceBody : AliasReturn.Packet PolyControls.tbl 1 forwardedTwiceBody :=
  (AliasReturn.compile PolyControls.tbl 1 forwardedTwiceBody).get (by rfl)

theorem twice_compiles :
    AliasEntry.compile twiceInput.table twiceInput.ast = some (.lambda forwardedTwiceBody twiceBody) := rfl

theorem twice_compiled_exact (v : Fin 1 → Common.Ty) (out : Computation) :
    Typed twice v out ↔ ((AliasEntry.Plan.lambda forwardedTwiceBody twiceBody).scheme (s := 1) twiceInput).Up v out :=
  AliasEntry.scheme_exact twiceInput _ v out

def twoPicks (a b : Computation) : twiceBody.code.Params := (a,b)

theorem two_picks_allowed (v : Fin 1 → Common.Ty) (capture a b : Computation) :
    twiceBody.code.Holds v (BoundLambda.env capture) (twoPicks a b) :=
  ⟨⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩⟩

theorem distinct_choices_shared_capture (v : Fin 1 → Common.Ty) (capture a b : Computation) :
    twiceBody.code.read v (BoundLambda.env capture) (twoPicks a b) =
      C690.FamilySemantics.productComp
        (GeneralizedCapture.closure a (C690.FamilySemantics.productComp a capture))
        (GeneralizedCapture.closure b (C690.FamilySemantics.productComp b capture)) := rfl

def effectfulTwiceBody : Resolved 1 :=
  .letE (.lam PolyControls.capturedRhs)
    (.letE (AliasWitness.forward 1 0) (.letE (AliasWitness.forward 1 0)
      (.pair (.pair (.var 1) (.var 0)) (.app PolyControls.sendAST (.lit .bool)))))
def effectfulInput : SymbolicEntry.Input 1 := ⟨PolyControls.tbl,.lam effectfulTwiceBody⟩
def effectfulTwice : Program 1 1 := .family effectfulInput

def effectfulBody : AliasReturn.Packet PolyControls.tbl 1 effectfulTwiceBody :=
  (AliasReturn.compile PolyControls.tbl 1 effectfulTwiceBody).get (by rfl)

theorem effectful_twice_actual :
    AliasEntry.candidate effectfulTwice = .symbolic effectfulInput (.lambda effectfulTwiceBody effectfulBody) := rfl

theorem effectful_twice_principal :
    ∃ a ∈ (AliasEntry.candidate effectfulTwice).results, ∀ v out, Typed effectfulTwice v out ↔ a.Up v out :=
  AliasEntry.actual_principal effectfulInput _ effectful_twice_actual

open Yulang.I143.C679.LetEta (comp_refl)
open C690.ValuationObstruction (positive negative result invalid_negative)

def effectfulPicks (a b : Computation) : effectfulBody.code.Params := ((a,b),())

theorem effectful_two_picks (capture a b : Computation) :
    effectfulBody.code.Holds positive (BoundLambda.env capture) (effectfulPicks a b) := by
  repeat' first | exact comp_refl _ | trivial | constructor

theorem effectful_read (v : Fin 1 → Common.Ty) (capture a b : Computation) :
    ∃ side, effectfulBody.code.read v (BoundLambda.env capture) (effectfulPicks a b) =
      C690.FamilySemantics.productComp
        (C690.FamilySemantics.productComp
          (GeneralizedCapture.closure a (C690.FamilySemantics.productComp a capture))
          (GeneralizedCapture.closure b (C690.FamilySemantics.productComp b capture))) side := ⟨_,rfl⟩

theorem effectful_int_centers_no_params (capture : Computation) (p : effectfulBody.code.Params) :
    ¬ effectfulBody.code.Holds negative (BoundLambda.env capture) p := by
  intro h
  exact invalid_negative h.2.2.2.2.2

end Yulang.I144.C692.AliasControls
