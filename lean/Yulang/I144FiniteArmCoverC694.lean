import Yulang.I144ProjectionUnionC694

namespace Yulang.I144.C694.FiniteCover
open C693.GenericFamily (Decl ArmCertificate semantics)
open C690.HandlerComposition (operation)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)

structure Cover (table : List (Decl n)) (r : Decl n) (arm : Resolved s) where
  count : Nat
  sample : Fin (count+1) → Fin r.locals → Common.Ty
  iff_all : ∀ v Γ input out,
    (∀ j, Typing (semantics table v) (operation Γ (r.interpret v) (sample j) input) arm.embed out) ↔
    ∀ l, Typing (semantics table v) (operation Γ (r.interpret v) l input) arm.embed out

def ofOne {table : List (Decl n)} {r : Decl n} {arm : Resolved s}
    (cert : ArmCertificate table r arm) : Cover table r arm :=
  ⟨0,fun _ => cert.assignment,fun v Γ a out =>
    ⟨fun all l => cert.transfer v Γ a l out (all 0),fun all _ => all cert.assignment⟩⟩

open RepresentativeObstruction (decl encode source unit body)
open ProjectionPath (Least)

theorem both_shapes_are_enough (target : Common.Ty) :
    (∀ x, Common.Subtype (encode x) target) ↔
      Common.Subtype (encode .top) target ∧ Common.Subtype (encode .bottom) target :=
  let arrow (x : Common.Ty) := Common.arrow x Common.rowEmpty (.base .unit) Common.rowEmpty
  TwoEndpoints.opposite_endpoints id arrow .top .bottom
    CommonEffectTypeNormalisation.subtype_top
    (fun x => (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨CommonEffectTypeNormalisation.bottom_subtype x,Common.rowLe_refl _,
       Common.subtype_refl _,Common.rowLe_refl _⟩) target

def endpoints (i : Fin 2) : Fin 1 → Common.Ty :=
  fun _ => Fin.cases .top (fun _ => .bottom) i

theorem all_from_type_shapes (S : List SemanticSignature) (Γ : List (Binding 1)) (a out : Computation)
    (arm : Resolved 1)
    (meaning : ∀ l : Fin 1 → Common.Ty, Least S (operation Γ source l a) arm.embed (pure (encode (l 0)))) :
    (∀ j : Fin 2, Typing S (operation Γ source (endpoints j) a) arm.embed out) ↔
      ∀ l : Fin 1 → Common.Ty, Typing S (operation Γ source l a) arm.embed out := by
  constructor
  · intro reps locals
    apply (meaning locals out).mpr
    have ht := ((meaning (endpoints 0) out).mp (reps 0)).1
    have hb := ((meaning (endpoints 1) out).mp (reps 1)).1
    have all := (both_shapes_are_enough out.1).mpr ⟨ht,hb⟩
    exact ⟨all (locals 0),Common.rowEmpty_le _⟩
  · intro all j; exact all (endpoints j)

def rawCover (table : List (Decl 0)) : Cover table decl body :=
  ⟨1,endpoints,fun v Γ a out =>
    all_from_type_shapes (semantics table v) Γ a out body (fun l _ =>
      Yulang.I143.C679.PurePairLet.mono_var (v := pure (encode (l 0))) rfl)⟩

open Projected.Controls (recombine least_recombined)

def recombinedCover (table : List (Decl 0)) : Cover table decl recombine :=
  ⟨1,endpoints,fun v Γ a out =>
    all_from_type_shapes (semantics table v) Γ a out recombine
      (fun l => least_recombined (semantics table v) Γ l a)⟩

end Yulang.I144.C694.FiniteCover
