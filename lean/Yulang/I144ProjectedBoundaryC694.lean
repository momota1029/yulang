import Yulang.I144ProjectedCertC694

namespace Yulang.I144.C694.Projected.Controls
open ProjectionPath
open RepresentativeObstruction (source unit encode encode_exact top_not_bottom)
open C693.GenericFamily (Decl semantics ArmCertificate)
open C690.HandlerComposition (operation)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)

def first : Resolved 1 := .fst (.var 0)
def second : Resolved 1 := .snd (.var 0)
def recombine : Resolved 1 := .pair first second

theorem least_recombined (S : List SemanticSignature) (Γ : List (Binding 1)) (l : Fin 1 → Common.Ty)
    (act : Computation) :
    Least S (operation Γ source l act) recombine.embed (pure (encode (l 0))) := by
  let Γ' := operation Γ source l act
  let x := l 0
  let arrow := Comp.arrow Common.model (pure x) unit
  have base : Least S Γ' (Resolved.var (scopes := 1) 0).embed (pure (Common.model.pair x arrow)) :=
    fun _ => Yulang.I143.C679.PurePairLet.mono_var rfl
  have fstL := min_fst x arrow base
  have sndL := min_snd x arrow base
  intro out
  constructor
  · intro h
    obtain ⟨a,b,left,right,bound⟩ := (Typing.pair_iff S Γ' _ _ out).mp h
    have la := (fstL a).mp left
    have lb := (sndL b).mp right
    have typed : Comp.le Common.model (pure (encode x)) (Common.model.pair a.1 b.1,Common.rowJoin a.2 b.2) :=
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨la.1,lb.1⟩,Common.rowEmpty_le _⟩
    exact C690.FamilySemantics.le_trans _ _ _ typed bound
  · intro h
    exact .pair ((fstL _).mpr (comp_refl _)) ((sndL _).mpr (comp_refl _))
      ⟨h.1,fun _ f => f.elim False.elim False.elim⟩

theorem recombining_has_no_representative (table : List (Decl 0)) :
    ArmCertificate table RepresentativeObstruction.decl recombine → False := by
  intro cert
  let l : Fin 1 → Common.Ty := cert.assignment
  let x := l 0
  let S := semantics table Fin.elim0
  have here := (least_recombined S [] l unit (pure (encode x))).mpr (comp_refl _)
  have move (y : Common.Ty) : Common.Subtype (encode y) (encode x) := by
    have typed := cert.transfer Fin.elim0 [] unit (fun _ => y) (pure (encode x)) here
    exact ((least_recombined S [] (fun _ => y) unit _).mp typed).1
  exact top_not_bottom (Common.subtype_trans ((encode_exact .top x).mp (move .top)).1
    ((encode_exact .bottom x).mp (move .bottom)).2)

def projectedFirst :=
  discover (table := RepresentativeObstruction.table) RepresentativeObstruction.decl first
def projectedSecond :=
  discover (table := RepresentativeObstruction.table) RepresentativeObstruction.decl second

theorem checked_readouts_cannot_certify_recombined :
    discover (table := RepresentativeObstruction.table) RepresentativeObstruction.decl recombine = none := by
  cases h : discover (table := RepresentativeObstruction.table) RepresentativeObstruction.decl recombine with
  | none => rfl
  | some p => exact (recombining_has_no_representative _ p).elim

end Yulang.I144.C694.Projected.Controls
