import Yulang.I146HigherPayloadReadbackC701

/-! Uniform syntax certification of the recovered higher-order lane.
Selection checks the authored binder and data constructors; it never
uses the allocated sites or a successful output as membership. -/
namespace Yulang.I146.C701.Signed.Higher

open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Scheme Valuation Outcome)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Covariant.Data (Shape checkedSubfragments)
open Yulang.I146.C701.Covariant (negativeCapture)

def parsePayload (j : Nat) : (t : Resolved s) → Option {p : Shape // payloadAt j p = t}
  | .var k => if fixed : j = k then some ⟨.root,congrArg Resolved.var fixed⟩ else none
  | .lit b => some ⟨.literal b,rfl⟩
  | .pair a b => do
    let l ← parsePayload j a
    let r ← parsePayload j b
    return ⟨.pair l.val r.val,by rw [payloadAt,l.property,r.property]⟩
  | .variant k a => do
    let p ← parsePayload j a
    return ⟨.variant k p.val,by rw [payloadAt,p.property]⟩
  | _ => none

theorem every_payload_has_syntax (p : Shape) (j : Nat) :
    (parsePayload j (payloadAt (s := s) j p)).isSome = true := by
  induction p with
  | root => simp [parsePayload,payloadAt]
  | literal b => rfl
  | pair l r il ir =>
    obtain ⟨a,known⟩ := Option.isSome_iff_exists.mp il
    obtain ⟨b,seen⟩ := Option.isSome_iff_exists.mp ir
    simp [parsePayload,payloadAt,known,seen,bind,Option.pure_def]
  | variant k p ih =>
    obtain ⟨q,seen⟩ := Option.isSome_iff_exists.mp ih
    simp [parsePayload,payloadAt,seen,bind,Option.pure_def]

def scanSource : (t : Resolved s) → Option {p : Shape // t = (payloadInput (s := s) p).body}
  | .lam (.app (.var 0) (.lam (.app (.var 0) data))) =>
    (parsePayload 1 data).map (fun p => ⟨p.val,by rw [payloadInput,p.property]⟩)
  | _ => none

theorem authored_source_is_in (p : Shape) :
    (scanSource (payloadInput (s := s) p).body).isSome = true := by
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp (every_payload_has_syntax (s := s) p 1)
  simp [payloadInput,scanSource,eq]

def receives : Program s n → Bool
  | .ground ⟨[],[],body⟩ => (scanSource body).isSome
  | _ => false

theorem syntax_check_is_only_source (i : Input s) :
    receives (Program.ground (n := n) i) = true ↔ ∃ p : Shape, i = payloadInput p := by
  constructor
  · intro side
    obtain ⟨decl,ctx,body⟩ := i
    cases decl with
    | cons _ _ => cases side
    | nil =>
      cases ctx with
      | cons _ _ => cases side
      | nil =>
        have check : (scanSource body).isSome = true := side
        obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp check
        exact ⟨p.val,congrArg (fun t : Resolved s => (⟨[],[],t⟩ : Input s)) p.property⟩
  · rintro ⟨p,rfl⟩
    exact authored_source_is_in p

theorem accepted_payload_readback (i : Input s) (h : receives (Program.ground (n := n) i) = true) :
    ∃ r : Readback (Port n), signedReadback i = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨p,rfl⟩ := (syntax_check_is_only_source i).mp h
  exact all_higher_payloads_are_actually_checked p

private def signedScheme : ∀ {s n} (i : Program s n), receives i = true → Scheme i
  | _,_,.family _,no => False.elim (by cases no)
  | _,_,.ground i,inSyntax =>
    match has : signedReadback i with
    | some r => groundScheme i r (by
        obtain ⟨q,yes,proof⟩ := accepted_payload_readback i inSyntax
        have eq := Option.some.inj (yes.symm.trans has)
        subst q
        exact proof)
    | none => False.elim (by
        obtain ⟨_,yes,_⟩ := accepted_payload_readback i inSyntax
        rw [has] at yes
        cases yes)

theorem signed_scheme_exact (i : Program s n) (h : receives i = true) (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (signedScheme i h).Up v out := by
  cases i with
  | family a => cases h
  | ground a =>
    obtain ⟨r,got,proof⟩ := accepted_payload_readback (n := n) a h
    simp only [signedScheme]
    split
    · rename_i returned scan
      have eq := Option.some.inj (scan.symm.trans got)
      subst returned
      exact proof out
    · rename_i empty
      rw [empty] at got
      cases got

def higherPayloadLayer : Layer := ⟨receives,signedScheme,signed_scheme_exact⟩

def knownSlices : Layer := combine checkedSubfragments higherPayloadLayer

theorem actual_higher_payload_residual_is_exact (i : Input s)
    (h : receives (Program.ground (n := n) i) = true) :
    let p : Program s n := .ground i
    ∃ a : Scheme p, advance knownSlices p (prepare p) = .returned [a] ∧
      ∀ out, (original p).Holds () out ↔ a.Up () out := by
  let p : Program s n := .ground i
  have accepted : knownSlices.test p = true := by
    change (checkedSubfragments.test p || receives p) = true
    have inside : receives p = true := h
    simp only [inside,Bool.or_true]
  have result := task_support_makes_single_checked_result knownSlices p (prepare p) (original p) rfl accepted
  exact ⟨knownSlices.scheme p accepted,result.1,result.2 ()⟩

theorem higher_self_from_actual_residual :
    let p : Program 1 1 := .ground negativeCapture
    ∃ a : Scheme p, advance knownSlices p (prepare p) = .returned [a] ∧
      ∀ out, (original p).Holds () out ↔ a.Up () out :=
  actual_higher_payload_residual_is_exact negativeCapture rfl

end Yulang.I146.C701.Signed.Higher
