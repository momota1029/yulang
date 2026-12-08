import Yulang.I146ScalarProfileReadbackC700

/-! Independent positive evidence of untypability. This check never
takes failure of a draft, readback, solver, or membership as evidence
for rejection. It is valid under arbitrary lexical bindings. -/
namespace Yulang.I146.C700.NoType

open CommonEffectRequestGeneration (Declarations Permission Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C699.Local.GroundScope (signatures signature_at)
open CommonEffectDeclarationInterpretation (lookup_interpretAll)
open Yulang.I143.C687.LiteralCallReject (isLiteral rejects_lit)

def wrongBoolean : Resolved s → Bool
  | .lit b => b != .bool
  | _ => false

def permissionBad (table : Declarations Empty) (op : Nat) (permission : Permission) : Bool :=
  match table[op]? with
  | none => true
  | some entered => !permission.allows entered.key

def invalid (table : Declarations Empty) : Resolved s → Bool
  | .lit _ | .emptyRecord | .var _ => false
  | .lam a | .fst a | .snd a | .variant _ a | .field _ a | .boundary _ a => invalid table a
  | .app f a => (isLiteral f.embed || invalid table f) || invalid table a
  | .letE a b | .pair a b | .record _ a b => invalid table a || invalid table b
  | .branch g a b => ((wrongBoolean g || invalid table g) || invalid table a) || invalid table b
  | .request op a => table[op]?.isNone || invalid table a
  | .handler p op a b c =>
    ((permissionBad table op p || invalid table a) || invalid table b) || invalid table c
termination_by structural t => t

theorem wrong_boolean_impossible (table : Declarations Empty) (Γ : List (Binding s))
    (t : Resolved s) (bad : wrongBoolean t = true) (row : Common.Row) :
    ¬ Typing (signatures table) Γ t.embed (.base .bool,row) := by
  cases t with
  | lit b =>
    intro typed
    have found := ((Typing.lit_iff _ _ _ _).mp typed).1
    have same := (CommonRigidHeadInspection.base_iff _ _).mp found
    subst b
    cases bad
  | _ => cases bad

theorem no_signature_if_missing (table : Declarations Empty) (op : Nat)
    (missing : table[op]? = none) : (signatures table)[op]? = none := by
  simp [signatures,lookup_interpretAll,missing]

theorem permission_cannot_match (table : Declarations Empty) (op : Nat) (p : Permission)
    (bad : permissionBad table op p = true)
    (d : CommonEffectRecursiveSource.SemanticSignature)
    (there : (signatures table)[op]? = some d) : ¬ p.allows d.key = true := by
  intro yes
  cases old : table[op]? with
  | none => rw [no_signature_if_missing table op old] at there; cases there
  | some e =>
    have eq := Option.some.inj ((signature_at table op e old).symm.trans there)
    subst d
    have h : p.allows e.key = true := yes
    simp [permissionBad,old,h] at bad

theorem invalid_sound (table : Declarations Empty) (t : Resolved s)
    (bad : invalid table t = true) (Γ : List (Binding s)) (out : Computation) :
    ¬ Typing (signatures table) Γ t.embed out := by
  induction t generalizing Γ out with
  | lam body ih =>
    intro typed
    cases typed with
    | lam inside _ => exact ih bad _ _ inside
  | app f a iF iA =>
    intro typed
    rcases Bool.or_eq_true_iff.mp bad with l|r
    · rcases Bool.or_eq_true_iff.mp l with direct|first
      · exact rejects_lit direct typed
      · cases typed with
        | app h _ _ => exact iF first _ _ h
    · cases typed with
      | app _ h _ => exact iA r _ _ h
  | letE a b iA iB =>
    intro typed
    rcases Bool.or_eq_true_iff.mp bad with l|r
    · cases typed with
      | letValue _ v _ | letComputed v _ _ => exact iA l _ _ v
    · cases typed with
      | letValue _ _ v | letComputed _ v _ => exact iB r _ _ v
  | pair a b iA iB =>
    intro typed
    cases typed with
    | pair x y _ => exact (Bool.or_eq_true_iff.mp bad).elim (fun h => iA h _ _ x) (fun h => iB h _ _ y)
  | record _ a b iA iB =>
    intro typed
    cases typed with
    | record x y _ _ => exact (Bool.or_eq_true_iff.mp bad).elim (fun h => iA h _ _ x) (fun h => iB h _ _ y)
  | branch g a b iG iA iB =>
    intro typed
    cases typed with
    | branch test yes no _ =>
      rcases Bool.or_eq_true_iff.mp bad with left|right
      · rcases Bool.or_eq_true_iff.mp left with root|lo
        · rcases Bool.or_eq_true_iff.mp root with known | byRecursion
          · exact wrong_boolean_impossible table Γ g known _ test
          · exact iG byRecursion _ _ test
        · exact iA lo _ _ yes
      · exact iB right _ _ no
  | fst a ih =>
    intro typed
    cases typed with
    | fst h _ => exact ih bad _ _ h
  | snd a ih =>
    intro typed
    cases typed with
    | snd h _ => exact ih bad _ _ h
  | field _ a ih =>
    intro typed
    cases typed with
    | field h _ => exact ih bad _ _ h
  | variant _ a ih =>
    intro typed
    cases typed with
    | variant h _ => exact ih bad _ _ h
  | request op a ih =>
    intro typed
    obtain ⟨sig,hit,_,_,arg,_,_⟩ := (Typing.request_iff _ _ _ _ _).mp typed
    rcases Bool.or_eq_true_iff.mp bad with no|error
    · have none : table[op]? = none := Option.isNone_iff_eq_none.mp no
      rw [no_signature_if_missing table op none] at hit
      cases hit
    · exact ih error _ _ arg
  | boundary _ a ih =>
    intro typed
    cases typed with
    | boundary h _ _ => exact ih bad _ _ h
  | handler p op a b c iA iB iC =>
    intro typed
    obtain ⟨sig,hit,allows,_,_,action,ret,opArm⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    rcases Bool.or_eq_true_iff.mp bad with either|badArm
    · rcases Bool.or_eq_true_iff.mp either with head|badRet
      · rcases Bool.or_eq_true_iff.mp head with badPermission|badAction
        · exact permission_cannot_match table op p badPermission sig hit allows
        · exact iA badAction _ _ action
      · exact iB badRet _ _ ret
    · obtain ⟨_,arm,_,_⟩ := opArm (fun _ => .base .unit)
      exact iC badArm _ _ arm
  | _ => cases bad

theorem applies_to_all_input_bindings (i : Input s) (evidence : invalid i.declarations i.body = true) :
    ¬ ∃ out, Declarative i out := fun ⟨out,h⟩ => invalid_sound _ _ evidence _ out h

open Yulang.I146.C700.BoolLedger (wrongGuard deniedRelay)
open Yulang.I144.C690.Controls (unionFixture)

theorem proves_wrong_guard : ¬ ∃ out, Declarative wrongGuard out :=
  applies_to_all_input_bindings _ rfl

theorem proves_missing_explicit_permission : ¬ ∃ out, Declarative deniedRelay out :=
  applies_to_all_input_bindings _ rfl

theorem historic_union_not_rejected_on_syntax : invalid unionFixture.declarations unionFixture.body = false := rfl

end Yulang.I146.C700.NoType
