import Yulang.I146AssemblySoundBasicsC698

/-! Constructor-inductive soundness of the *actual* shared-tail emitter's
internal ledger. Successful observable programs are typed whenever the
emitted call inequalities hold. Closing those obligations is separate. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr Binding SemanticSignature)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR (RowIR)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C687.Subsumption (typing)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I145.C698.Relation (familySignature familySignature_lookup)

set_option maxHeartbeats 6000000

theorem actual_compiler_checks_type (table : Table n) (t : Resolved s) (v : Fin n → Common.Ty)
    (p : Port n → Computation) (centers : Centers v p)
    (env : List (Option (Node n))) (Γ : List (Binding s)) (safe : Ctx p env Γ)
    (before after : Build n) (q : Node n) (ran : compile table env t before = some (q,after)) :
    Contains before after ∧
      (Checks s p after → Typing (semantics (fromFamily table) v) Γ t.embed (q.eval s p)) := by
  induction t generalizing env Γ before after q with
  | var i =>
    simp only [compile,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨item,f,x,existsHere,rfl,rfl⟩ := ran
    subst item
    exact ⟨keeps_refl _,fun _ => (mono_var (safe i x f)).mpr (comp_refl _)⟩
  | lit b =>
    simp [compile] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨keeps_refl _,fun _ => .lit (comp_refl _)⟩
  | emptyRecord =>
    simp [compile] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨keeps_refl _,fun _ => .emptyRecord (comp_refl _)⟩
  | lam a _ => cases ran
  | boundary a b _ => cases ran
  | app a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,y,j,yr,applies⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    have B := hb _ _ safe _ _ _ yr
    have C := symbol_call_sound (S := semantics (fromFamily table) v) (Γ := Γ) (p := p)
      (f := a.embed) (x := b.embed) applies
    exact ⟨keeps_trans A.1 (keeps_trans B.1 C.1),
      fun ok => C.2 ok (A.2 (checks_restrict (keeps_trans B.1 C.1) ok)) (B.2 (checks_restrict C.1 ok))⟩
  | pair a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    have B := hb _ _ safe _ _ _ yr
    exact ⟨keeps_trans A.1 B.1,fun ok => .pair (A.2 (checks_restrict B.1 ok)) (B.2 ok) (comp_refl _)⟩
  | fst a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,k,xr,ran⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    split at ran
    · rename_i x₁ x₂ same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      refine ⟨A.1,fun ok => Typing.fst (b := x₂.eval Common.model (Shared.decode s p)) ?_ (comp_refl _)⟩
      have h := A.2 ok
      unfold Node.eval at h
      rw [same] at h
      exact h
    · cases ran
  | snd a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,k,xr,ran⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    split at ran
    · rename_i x₁ x₂ same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      refine ⟨A.1,fun ok => Typing.snd (a := x₁.eval Common.model (Shared.decode s p)) ?_ (comp_refl _)⟩
      have h := A.2 ok
      unfold Node.eval at h
      rw [same] at h
      exact h
    · cases ran
  | record tag a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,y,j,yr,ran⟩ := ran
    split at ran
    · rename_i width
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have A := ha _ _ safe _ _ _ xr
      have B := hb _ _ safe _ _ _ yr
      exact ⟨keeps_trans A.1 B.1,fun ok => .record (A.2 (checks_restrict B.1 ok))
        (B.2 ok) (record_floor p s y.value width) (comp_refl _)⟩
    · cases ran
  | field tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,value,f,rfl,rfl⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    exact ⟨A.1,fun ok => .field (typing (A.2 ok)
      ⟨field_projection p s tag x.value value f,Common.rowLe_refl _⟩) (comp_refl _)⟩
  | variant tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,rfl,rfl⟩ := ran
    have A := ha _ _ safe _ _ _ xr
    exact ⟨A.1,fun ok => .variant (A.2 ok) (comp_refl _)⟩
  | branch c a b hc ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨z,i,zr,ran⟩ := ran
    split at ran
    · rename_i guardShape
      simp only [ Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,j,xr,y,k,yr,rfl,rfl⟩ := ran
      have C := hc _ _ safe _ _ _ zr
      have A := ha _ _ safe _ _ _ xr
      have B := hb _ _ safe _ _ _ yr
      refine ⟨keeps_trans C.1 (keeps_trans A.1 B.1),fun ok => .branch ?_
        (A.2 (checks_restrict B.1 ok)) (B.2 ok) (comp_refl _)⟩
      have check := C.2 (checks_restrict (keeps_trans A.1 B.1) ok)
      unfold Node.eval at check
      rw [guardShape] at check
      exact check
    · cases ran
  | letE a b ha hb =>
    simp only [compile] at ran
    split at ran
    · cases ran
    · simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
      have A := ha _ _ safe _ _ _ xr
      have B := hb _ _ (ctx_cons safe) _ _ _ yr
      exact ⟨keeps_trans A.1 B.1,fun ok => .letComputed (A.2 (checks_restrict B.1 ok))
        (B.2 ok) (comp_refl _)⟩
  | request op a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,decl,found,ran⟩ := ran
    split at ran
    · rename_i unitTy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have A := ha _ _ safe _ _ _ xr
      refine ⟨A.1,fun ok => ?_⟩
      let d := familySignature v decl
      have arg := A.2 ok
      unfold Node.eval at arg
      rw [unitTy] at arg
      apply Typing.request (signature := d) (locals := Fin.elim0)
        (familySignature_lookup table v op decl found) arg
      · change Common.Subtype (v decl.center) (p (.center decl.center)).1
        rw [centers]
        exact Common.subtype_refl _
      · intro j mem
        exact mem.imp id (fun bit => bit.elim id False.elim)
    · cases ran
  | handler perm op a b c ha hb hc =>
    simp only [compile,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨d,found,ran⟩ := ran
    split at ran
    · rename_i allowed
      simp only [ Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,xr,y,j,yr,z,k,zr,rfl,rfl⟩ := ran
      have A := ha _ _ safe _ _ _ xr
      have B := hb _ _ (ctx_cons safe) _ _ _ yr
      let signature := familySignature v d
      refine ⟨keeps_trans A.1 (keeps_trans B.1 (hc _ _ (ctx_cons (ctx_skip (b := .mono (pure .top)) safe)) _ _ _ zr).1),fun ok => ?_⟩
      have C := hc _ _ (ctx_cons (ctx_skip (b := .mono
        (pure (Comp.arrow Common.model (pure (v d.center)) (x.eval s p)))) safe)) _ _ _ zr
      have xt := A.2 (checks_restrict (keeps_trans B.1 C.1) ok)
      have yt := B.2 (checks_restrict C.1 ok)
      have zt := C.2 ok
      exact Typing.handler (signature := signature)
        (familySignature_lookup table v op d found) allowed xt yt (fun _ => zt)
        (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)
    · cases ran

end Yulang.I146.C698.Shared.Assembly
