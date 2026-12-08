import Yulang.I146GroundInterpretC699
import Yulang.I146GroundRelayLawC698

/-! Exact request and handler construction at closed or independently
reopened local types. No operand may be silently widened or erased. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRecursiveSource (Typing Binding Expr SemanticSignature)
open CommonEffectRequestGeneration (Computation Declaration Declarations Permission localEnv)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R joined merged requestCode handlerPorts liftType)
open Yulang.I146.C698.Shared.Assembly.Ground (rawEffects request_of_relay authored_relay_request relay_bool_names)
open Yulang.I146.C699.Local (plug plug_at)
open Yulang.I145.C697.Emitter (eqTy_sound)
open Yulang.I145.C697.ActionScope (join_down)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I144.C690.HandlerComposition (returns operation joinArms arm_minima)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty rowJoin)
open CommonEffectDeclarationInterpretation (interpret)

theorem closed_request_min {s : Nat} {S : List SemanticSignature} {Γ : List (Binding s)}
    {op : Nat} {body : Expr s} {a : Computation} (d : SemanticSignature)
    (whereD : S[op]? = some d) (sent : Minimum S Γ body a)
    (ret : Common.Ty) (inp : ∀ v : Fin d.locals → Common.Ty, d.input v = a.1)
    (outp : ∀ v : Fin d.locals → Common.Ty, d.output v = ret) (result : Computation) :
    Typing S Γ (.request op body) result ↔
      Comp.le Common.model (ret,rowJoin a.2 (rawEffects s d)) result := by
  rw [Typing.request_iff]
  constructor
  · rintro ⟨sig,located,indices,row,payload,value,outRow⟩
    have eq : sig = d := Option.some.inj (located.symm.trans whereD)
    subst sig
    have small := (sent _).mp payload
    rw [outp] at value
    exact ⟨value,fun j h => outRow j (join_down small.2 (Common.rowLe_refl _) j h)⟩
  · intro fits
    let indices : Fin d.locals → Common.Ty := fun _ => .bottom
    refine ⟨d,whereD,indices,a.2,(sent _).mpr ?_,?_ ,fits.2⟩
    · rw [inp]
      cases a
      exact comp_refl _
    · rw [outp]
      exact fits.1

theorem emitted_request_exact (table : Declarations Empty) (γ : Port n → Computation)
    (Γ : List (Binding s)) (i : Nat) (d : Declaration Empty) (found : table[i]? = some d)
    (body : Expr s) {input result : Code n} (haveMin : Minimum (signatures table) Γ body (valCode s γ input))
    (edge : requestCode d input = some result) :
    Minimum (signatures table) Γ (.request i body) (valCode s γ result) := by
  unfold requestCode at edge
  have atS := signature_at table i d found
  let signature := interpret Empty.elim d
  split at edge
  · rename_i zero
    split at edge
    · rename_i eq
      obtain rfl := Option.some.inj edge.symm
      have eqTy := eqTy_sound _ _ eq
      intro out
      have inSig (locals : Fin signature.locals → Common.Ty) :
          signature.input locals = (valCode s γ input).1 := by
        change Fin d.locals → Common.Ty at locals
        change d.input.eval Common.model (localEnv Empty.elim locals) = input.ty.eval Common.model (decode s γ)
        calc
          _ = (liftType zero d.input).eval Common.model (decode s γ) :=
            (closed_signature_type_eval s γ d zero d.input locals).symm
          _ = _ := congrArg (TyTerm.eval Common.model (decode s γ)) eqTy.symm
      have outSig (locals : Fin signature.locals → Common.Ty) :
          signature.output locals = (liftType zero d.output).eval Common.model (decode s γ) :=
        (closed_signature_type_eval s γ d zero d.output locals).symm
      refine (closed_request_min signature atS haveMin _ inSig outSig out).trans ?_
      unfold valCode
      change Comp.le Common.model (_,rowJoin _ (rawEffects s signature)) out ↔
        Comp.le Common.model (_, (joined input.row (Yulang.I146.C698.Shared.Assembly.Ground.rows (d.key :: d.extra))).eval
          Common.model (decode s γ)) out
      rw [ground_row_join,raw_rows_eval]
      rfl
    · cases edge
  · split at edge
    · rename_i relay
      obtain rfl := Option.some.inj edge.symm
      intro out
      refine (authored_relay_request table Γ i d found relay body (valCode s γ input) haveMin out).trans ?_
      change Comp.le Common.model (_,rowJoin _ (rawEffects s signature)) out ↔
        Comp.le Common.model (_, (joined input.row (Yulang.I146.C698.Shared.Assembly.Ground.rows (d.key :: d.extra))).eval
          Common.model (decode s γ)) out
      rw [ground_row_join,raw_rows_eval]
      rfl
    · cases edge

theorem opened_arm_matches (s : Nat) (γ : Port n → Computation)
    (d : Declaration Empty) (slot : Nat) {action arg cont : Code n}
    (cut : CV slot action) (opened : handlerPorts d action slot = some (arg,cont))
    (locals : Fin (interpret Empty.elim d).locals → Common.Ty) :
    ∃ fresh : Computation,
      valCode s (plug γ slot fresh) arg = pure ((interpret Empty.elim d).input locals) ∧
      valCode s (plug γ slot fresh) cont = pure (Comp.arrow Common.model
        (pure ((interpret Empty.elim d).output locals)) (valCode s γ action)) := by
  by_cases zero : d.locals = 0
  · simp [handlerPorts,zero] at opened
    obtain ⟨rfl,rfl⟩ := opened
    refine ⟨γ (.site slot),?_,?_⟩
    · change ((liftType zero d.input).eval Common.model (decode s (plug γ slot (γ (.site slot)))),rowEmpty) = _
      rw [closed_signature_type_eval]
      rfl
    · change pure (Comp.arrow Common.model
        (pure ((liftType zero d.output).eval Common.model (decode s (plug γ slot (γ (.site slot))))))
        (valCode s (plug γ slot (γ (.site slot))) action)) = _
      rw [closed_signature_type_eval,earlier_codes_do_not_change s γ slot _ action cut]
      rfl
  · by_cases relay : Yulang.I146.C698.Shared.Assembly.Ground.relay d = true
    · simp [handlerPorts,zero,relay] at opened
      obtain ⟨rfl,rfl⟩ := opened
      obtain ⟨chosen,inEq,outEq⟩ := relay_bool_names d relay
      let fresh : Computation := (locals chosen,rowEmpty)
      have i : (interpret Empty.elim d).input locals = locals chosen := by
        change d.input.eval Common.model (localEnv Empty.elim locals) = _
        rw [inEq]
        rfl
      have o : (interpret Empty.elim d).output locals = locals chosen := by
        change d.output.eval Common.model (localEnv Empty.elim locals) = _
        rw [outEq]
        rfl
      refine ⟨fresh,?_,?_⟩
      · change ((plug γ slot fresh (.site slot)).1,rowEmpty) = _
        rw [plug_at,i]
        rfl
      · change pure (Comp.arrow Common.model
          (pure (plug γ slot fresh (.site slot)).1) (valCode s (plug γ slot fresh) action)) = _
        rw [plug_at,earlier_codes_do_not_change s γ slot _ action cut,o]
    · simp [handlerPorts,zero,relay] at opened

theorem ground_handler_join (s : Nat) (γ : Port n → Computation)
    (table : Declarations Empty) (Γ : List (Binding s)) (d : Declaration Empty)
    (op : Nat) (found : table[op]? = some d)
    (perm : Permission) (allowed : perm.allows d.key = true)
    (act ret arm : Expr s) (x y z : Code n)
    (A : Minimum (signatures table) Γ act (valCode s γ x))
    (B : Minimum (signatures table) (returns Γ (valCode s γ x)) ret (valCode s γ y))
    (C : ∀ locals, Minimum (signatures table)
      (operation Γ (interpret Empty.elim d) locals (valCode s γ x)) arm (valCode s γ z))
    (remaining : R n)
    (ran : Yulang.I146.C698.Shared.IR.render (.minus [d.key] (Yulang.I146.C698.Shared.IR.fromRowTerm x.row))
      = some remaining) :
    Minimum (signatures table) Γ (.handler perm op act ret arm)
      (valCode s γ ⟨merged y.ty z.ty,joined remaining (joined y.row z.row)⟩) := by
  let sig := interpret Empty.elim d
  have armExact out := arm_minima (signatures table) Γ perm op sig
    (signature_at table op d found) allowed act ret arm _ _ out (fun _ => valCode s γ z) A B C
  have effEq := Yulang.I146.C698.Shared.IR.render_exact s γ (.minus [d.key]
    (Yulang.I146.C698.Shared.IR.fromRowTerm x.row)) remaining ran
  change remaining.eval Common.model (decode s γ) =
    CommonSignedRows.commonResidual [d.key] ((Yulang.I146.C698.Shared.IR.fromRowTerm x.row).eval s γ) at effEq
  rw [Yulang.I146.C698.Shared.IR.eval_from_row] at effEq
  have rowEq :
    (valCode s γ ⟨merged y.ty z.ty,joined remaining (joined y.row z.row)⟩).2 =
      (joinArms sig (valCode s γ x) (valCode s γ y) (valCode s γ z)).2 := by
    change (joined remaining (joined y.row z.row)).eval Common.model (decode s γ) = _
    rw [ground_row_join,ground_row_join,effEq]
    rfl
  have verts := merged_value s γ y.ty z.ty
  intro out
  refine (armExact out).trans ⟨?_,?_⟩
  · intro h
    have actual := h (fun _ => .bottom)
    exact ⟨Common.subtype_trans verts.1 actual.1,rowEq.symm ▸ actual.2⟩
  · intro h _
    exact ⟨Common.subtype_trans verts.2 h.1,rowEq ▸ h.2⟩

end Yulang.I146.C699.Local.GroundScope
