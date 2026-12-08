import Yulang.I145UsedArmC696
import Yulang.I144TiedPrivateRelayC693

namespace Yulang.I145.C696.Operation

open Yulang.I144
open Yulang.I144.C693
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Typing Binding SemanticSignature)
open C690.HandlerComposition (operation)
open C690.CaptureTransport (typing_refines)
open Yulang.I141.C675 (Resolved)
open C693.GroundSchema (declaration)
open Common (Ty)

/-- It is a syntactic side condition on a paired use, not proof search
through inferred types. Monomorphic declarations need no such check. -/
def certifiedArm (d : Declaration Empty) (arm : Resolved s) : Bool :=
  decide (d.locals = 0) ||
    (allowedArm d arm &&
      (!(boundUses 0 1 arm).relay || decide (d.input = d.output)))

theorem syntactic_observations (arm : Resolved s) :
    RelayScope.allows
      (Scope.mask (boundUses 0 1 arm).payload (boundUses 0 1 arm).resume 0) 0 arm = true :=
  (Scope.allows_iff_flags _ _ 0 arm).mpr ⟨id,id⟩

theorem certified_transfer (d : Declaration Empty) (arm : Resolved s)
    (accept : certifiedArm d arm = true) (S : List SemanticSignature)
    (Γ : List (Binding s)) (act : Computation)
    (l : Fin d.locals → Ty) (out : Computation) :
    Typing S (operation Γ (sig d) (chooseLocals d (boundUses 0 1 arm)) act) arm.embed out →
      Typing S (operation Γ (sig d) l act) arm.embed out := by
  intro typed
  by_cases mono : d.locals = 0
  · have eq : l = chooseLocals d (boundUses 0 1 arm) := by
      funext j
      exact (Nat.not_lt_zero j.val (mono ▸ j.isLt)).elim
    rwa [eq]
  · have accepted := (Bool.or_eq_true_iff.mp accept).resolve_left
      (fun h => mono (of_decide_eq_true h))
    have allowed := (Bool.and_eq_true_iff.mp accepted).1
    let u := boundUses 0 1 arm
    have order := used_one_sided d arm allowed
    have scope := syntactic_observations arm
    cases relay : u.relay with
    | false =>
      have only : MaskedScope.uses (Scope.mask u.payload u.resume 0) arm = true := by
        rw [← Scope.no_relay 0 arm _ relay]
        exact scope
      have carried := typing_refines typed (mid_refines d u act l S Γ order)
      exact (MaskedScope.transport S arm _ _ _ only (mid_agrees d u act l S Γ) out).mp carried
    | true =>
      have tieBool := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).resolve_left
        (by change (!u.relay) ≠ true; simp [relay])
      have same : d.input = d.output := of_decide_eq_true tieBool
      have tie : GenericFamily.tied (declaration d).arg (declaration d).result = true := by
        simp [declaration,GenericFamily.tied,same]
      let init := GenericFamily.relaySite (declaration d) tie Fin.elim0 (chooseLocals d u) Γ act
      let next := GenericFamily.relaySite (declaration d) tie Fin.elim0 l Γ act
      exact C694.RelayRefinement.transfer S arm _ _ _ 0 act init next scope
        (selected_observation d u act l S Γ order) out typed

theorem exact_certified_arm (d : Declaration Empty) (arm : Resolved s)
    (accept : certifiedArm d arm = true) (S : List SemanticSignature)
    (Γ : List (Binding s)) (act out : Computation) :
    (∀ l, Typing S (operation Γ (sig d) l act) arm.embed out) ↔
    Typing S (operation Γ (sig d) (chooseLocals d (boundUses 0 1 arm)) act) arm.embed out :=
  ⟨fun all => all _,fun typed l => certified_transfer d arm accept S Γ act l out typed⟩

def nativeArm {table : List (GenericFamily.Decl 0)} (d : Declaration Empty) (arm : Resolved s)
    (accept : certifiedArm d arm = true) : GenericFamily.ArmCertificate table (declaration d) arm :=
  ⟨chooseLocals d (boundUses 0 1 arm),fun v Γ act l out typed => by
    have empty : v = Fin.elim0 := by funext j; exact Fin.elim0 j
    subst v
    exact certified_transfer d arm accept _ Γ act l out typed⟩

end Yulang.I145.C696.Operation
