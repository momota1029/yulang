import Yulang.I147ScalarRawValuesC704

/-! The frozen scalar action grammar constructs an actual ordinary
ground value. Its declaration tests are source syntax, and no
successful typing or check is assumed. -/
namespace Yulang.I147.C704.ScalarProof

open CommonEffectRequestGeneration (Declaration Declarations)
open Core.PresenceGeneration (TyTerm CompTerm)
open Inference (Base)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (eqTy)
open Yulang.I146.C698.Shared.Assembly (Value)
open Yulang.I146.C698.Shared.Assembly.Ground

theorem baseType_some {a : TyTerm α} {b : Base} (found : baseType a = some b) :
    a = .base b := by
  cases a <;> cases found <;> rfl

theorem literal_payload_code_is_valid (b : Base) : Valid (.pure (.base b) : Code n) :=
  ⟨.base b,raw_none,raw_none⟩

theorem relay_local_count_is_one (d : Declaration Empty) (h : relay d = true) :
    d.locals = 1 := by
  unfold relay at h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem literal_request_has_an_actual_scoped_result
    (d : Declaration Empty) (b : Base) (known : requestHasBasePayload d b = true) :
    ∃ out : Code n, requestCode d (.pure (.base b)) = some out ∧ Valid out := by
  rcases Bool.or_eq_true_iff.mp known with relayTest | simple
  · have locals := relay_local_count_is_one d relayTest
    have nonempty : ¬ d.locals = 0 := by omega
    refine ⟨⟨.base b,joined .empty (rows (d.key::d.extra))⟩,?_,?_⟩
    · simp [requestCode,nonempty,relayTest,CompTerm.pure]
    · exact ⟨.base b,raw_none,raw_ground_joined (a := .empty) raw_none (raw_joins (n := n) (d.key :: d.extra))⟩
  · obtain ⟨zIn,output⟩ := Bool.and_eq_true_iff.mp simple
    obtain ⟨zero,accepts⟩ := Bool.and_eq_true_iff.mp zIn
    have localZero : d.locals = 0 := beq_iff_eq.mp zero
    have sender := baseType_some (beq_iff_eq.mp accepts)
    obtain ⟨c,rawOut⟩ := Option.isSome_iff_exists.mp output
    have ret := baseType_some rawOut
    have argTy : liftType (n := n) localZero d.input = .base b := by rw [sender]; rfl
    have resTy : liftType (n := n) localZero d.output = .base c := by rw [ret]; rfl
    have reflex : eqTy (.base b : Value n) (.base b) = true := by cases b <;> rfl
    refine ⟨⟨.base c,joined .empty (rows (d.key::d.extra))⟩,?_,?_⟩
    · simp [requestCode,localZero,CompTerm.pure,argTy,resTy,reflex]
    · exact ⟨.base c,raw_none,raw_ground_joined (a := .empty) raw_none (raw_joins (n := n) (d.key :: d.extra))⟩

theorem scalar_action_compiles_while_preserving_all_certified_raw_names
    (ds : Declarations Empty) (es : List (Code n)) (good : ∀ x ∈ es, Valid x)
    (t : Resolved s) (k : Nat) (known : scalarAction ds es.length t = true) :
    ∃ a, compile ds es t k = some (a,k) ∧ Valid a := by
  induction t generalizing k with
  | var j =>
    have fit : j < es.length := of_decide_eq_true known
    let x := es[j]
    have found : es[j]? = some x := List.getElem?_eq_getElem fit
    exact ⟨x,by simp [compile,found,bind,Option.pure_def],good x (List.getElem_mem fit)⟩
  | lit b =>
    exact ⟨_,rfl,literal_payload_code_is_valid b⟩
  | emptyRecord => exact ⟨_,rfl,⟨.empty,raw_none,raw_none⟩⟩
  | pair a b A B =>
    have flag := Bool.and_eq_true_iff.mp known
    obtain ⟨a',ha,va⟩ := A k flag.1
    obtain ⟨b',hb,vb⟩ := B k flag.2
    exact ⟨_,by simp [compile,ha,hb,bind,Option.pure_def],paired_ground_codes_are_valid va vb⟩
  | variant tag x IH =>
    obtain ⟨a,ran,good⟩ := IH k known
    exact ⟨⟨.variant tag a.ty,a.row⟩,by simp [compile,ran,bind,Option.pure_def],⟨.variant tag good.printable,good.value,good.row⟩⟩
  | request op payload IH =>
    cases payload <;> try cases known
    case lit b =>
      cases key : ds[op]? with
      | none => simp [scalarAction,key] at known
      | some d =>
        have passed : requestHasBasePayload d b = true := by simpa [scalarAction,key] using known
        obtain ⟨out,ran,good⟩ := literal_request_has_an_actual_scoped_result (n := n) d b passed
        exact ⟨out,by simp [compile,key,ran,bind,Option.pure_def],good⟩
  | branch c a b C A B =>
    cases c <;> try cases known
    case lit b₀ =>
      cases b₀ <;> try cases known
      case bool =>
        have branchFlags := Bool.and_eq_true_iff.mp known
        obtain ⟨a',ha,va⟩ := A k branchFlags.1
        obtain ⟨b',hb,vb⟩ := B k branchFlags.2
        have surface := merging_valid_ground_values_preserves_public_syntax_and_raw_names va.printable vb.printable va.value vb.value
        refine ⟨⟨merged a'.ty b'.ty,joined .empty (joined a'.row b'.row)⟩,?_ ,
          ⟨surface.1,surface.2,raw_ground_joined (a := .empty) raw_none (raw_ground_joined va.row vb.row)⟩⟩
        have test : eqTy (.base .bool : Value n) (.base .bool) = true := rfl
        simp [compile,ha,hb,bind,Option.pure_def,CompTerm.pure,test]
  | app | letE | lam | fst | snd | record | field | handler | boundary => cases known

end Yulang.I147.C704.ScalarProof
