import Yulang.I144ProjectedReadoutC694

namespace Yulang.I144.C694.Projected
open ProjectionPath
open C693.GenericFamily
open C690.HandlerComposition (operation)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRecursiveSource (Binding BindingLookup Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C679.LetEta (pure)

variable {r : Decl n} {t : TyTerm (Empty ⊕ Fin r.locals)}

theorem term_transport (view : Readout r t s e) (root : r.arg = .authored t)
    (S : List SemanticSignature) (v : Fin n → Common.Ty) (Γ : List (Binding s))
    (action : Computation) (old now : Fin r.locals → Common.Ty)
    (ways : ∀ q ∈ demands view, Common.Subtype (q.eval Common.model (localEnv Empty.elim now))
      (q.eval Common.model (localEnv Empty.elim old))) (out : Computation) :
    Typing S (operation Γ (r.interpret v) old action) e.embed out →
    Typing S (operation Γ (r.interpret v) now action) e.embed out := by
  induction view generalizing out with
  | path rootPath walk =>
    intro h
    have typed := (rooted_least rootPath walk (localEnv Empty.elim old) S
      (operation Γ (r.interpret v) old action)
      (by simp [operation,Decl.interpret,root,Centre.eval]) out).mp h
    apply (rooted_least rootPath walk (localEnv Empty.elim now) S
      (operation Γ (r.interpret v) now action)
      (by simp [operation,Decl.interpret,root,Centre.eval]) out).mpr
    exact ⟨Common.subtype_trans (ways _ (by simp [demands])) typed.1,typed.2⟩
  | relay linked bound =>
    obtain ⟨rfl,rfl⟩ := C693.RelayScope.relay_shape 0 _ _ linked
    let a := subtypeRelaySite r bound v old Γ action
    let b := subtypeRelaySite r bound v now Γ action
    exact fun h => (b.models S out).mpr ((a.models S out).mp h)
  | outer j far =>
    intro h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le far
    subst j
    have irrel : ∀ l, BindingLookup S (operation Γ (r.interpret v) l action) (2+k) out ↔
        BindingLookup S Γ k out := by
      intro l
      simp only [operation,BindingLookup,show 2+k = k+1+1 by omega,List.getElem?_cons_succ]
    exact (Typing.var_iff _ _ _ _).mpr
      ((irrel now).mpr ((irrel old).mp ((Typing.var_iff _ _ _ _).mp h)))
  | lit b => intro h; cases h with | lit le => exact .lit le
  | empty => intro h; cases h with | emptyRecord le => exact .emptyRecord le
  | pair a b ia ib =>
    intro h; cases h with
    | pair x y le =>
      exact .pair (ia (fun t h => ways t (List.mem_append_left _ h)) _ x)
        (ib (fun t h => ways t (List.mem_append_right _ h)) _ y) le
  | record label a b ia ib =>
    intro h; cases h with
    | record x y width le =>
      exact .record (ia (fun t h => ways t (List.mem_append_left _ h)) _ x)
        (ib (fun t h => ways t (List.mem_append_right _ h)) _ y) width le
  | variant label a ia =>
    intro h; cases h with
    | variant x le => exact .variant (ia ways _ x) le
  | branch g a b ig ia ib =>
    intro h; cases h with
    | branch check x y le =>
      exact .branch
        (ig (fun t h => ways t (List.mem_append_left _ (List.mem_append_left _ h))) _ check)
        (ia (fun t h => ways t (List.mem_append_left _ (List.mem_append_right _ h))) _ x)
        (ib (fun t h => ways t (List.mem_append_right _ h)) _ y) le

def fromReadout {table : List (Decl n)} (view : Readout r t s e)
    (root : r.arg = .authored t) (ok : checked view = true) : ArmCertificate table r e :=
  let chosen := extreme (flags view)
  ⟨chosen,fun v Γ action l out typed =>
    term_transport view root (semantics table v) v Γ action chosen l
      (fun q hit =>
        from_variance q (extendFlags (flags view)) (localEnv Empty.elim l)
          (localEnv Empty.elim chosen) (extremal_types (flags view) l)
          (locals_rows_equal l chosen) true (List.all_eq_true.mp ok q hit))
      out typed⟩

def discover {table : List (Decl n)} (r : Decl n) (arm : Yulang.I141.C675.Resolved s) :
    Option (ArmCertificate table r arm) :=
  match h : r.arg with
  | .authored t => do
    let view ← searchView r t arm
    if ok : checked view = true then some (fromReadout view h ok) else none
  | _ => none

end Yulang.I144.C694.Projected
