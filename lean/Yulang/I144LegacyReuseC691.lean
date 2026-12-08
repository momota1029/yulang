import Yulang.I144CapturedActualC691
import Yulang.I143EchoApply687

/-! When the new certifier declines a raw formula, an actual returned
alternative from the frozen replay may still have an exact independent
receipt. Recover its parameters without guessing the result list. -/
namespace Yulang.I144.C691.InheritedGround
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I141.C675 (Alternative)
open Yulang.I143.C687

theorem begin_member (i : Input s) (ad : i.Admissible) (a : Alternative s)
    (m : a ∈ (Yulang.I143.C678.resume i).alternatives) :
    ∃ p ∈ (C690.EntryPoint.beginGround (n := n) i).results, ∀ out,
      p.Up () out ↔ ∃ r v, Comp.le Common.model (a.instantiate r v) out := by
  unfold C690.EntryPoint.beginGround
  split
  · split
    · rename_i head rest prev
      have ma : a ∈ head :: rest := by rw [prev] at m; exact m
      let entry : {x // x ∈ head :: rest} := ⟨a,ma⟩
      let scheme := C690.EntryPoint.groundScheme (n := n) i a (fun r v =>
        Yulang.I143.C678.resume_sound i ad a m r v)
      refine ⟨scheme,?_,?_⟩
      · exact List.mem_map.mpr ⟨entry,List.mem_attach _ _,rfl⟩
      · intro out
        exact ⟨fun ⟨p,h⟩ => ⟨p.1,p.2,h⟩,fun ⟨r,v,h⟩ => ⟨(r,v),h⟩⟩
    · rename_i f prev
      rw [prev] at m
      exact False.elim (List.not_mem_nil m)
    · rename_i noAlt noDeferred
      cases eq : Yulang.I143.C678.resume i with
      | malformedDeclarations | rejected | deferred =>
        rw [eq] at m
        exact False.elim (List.not_mem_nil m)
      | inferred xs =>
        cases xs with
        | nil =>
          rw [eq] at m
          exact False.elim (List.not_mem_nil m)
        | cons q qs => exact False.elim (noAlt q qs eq)
  · contradiction

theorem fallback_member (i : Input s) (ad : i.Admissible) (inside : F (Program.ground (n := n) i))
    (declines : C690.GroundClosure.close (raw i) = none) (a : Alternative s)
    (m : a ∈ (Yulang.I143.C678.resume i).alternatives) :
    ∃ p ∈ (run (Program.ground (n := n) i)).results, ∀ out,
      p.Up () out ↔ ∃ r v, Comp.le Common.model (a.instantiate r v) out := by
  obtain ⟨old,hit,proof⟩ := begin_member (n := n) i ad a m
  have inside' : test (Program.ground (n := n) i) = true := inside
  simp only [run,inside',ite_true,ground]
  cases h : C690.EntryPoint.beginGround (n := n) i with
  | returned xs =>
    rw [h] at hit
    simp only [declines,ofLegacy,Outcome.results]
    exact ⟨lift old,List.mem_map.mpr ⟨old,hit,rfl⟩,proof⟩
  | _ => rw [h] at hit; exact False.elim (List.not_mem_nil hit)

theorem receipt_image (i : Input s) (ad : i.Admissible) (inside : F (Program.ground (n := n) i))
    (declines : C690.GroundClosure.close (raw i) = none)
    (receipt : DeferredReceipt.checked i = true) (out : Computation) :
    Declarative i out ↔ ∃ p ∈ (run (Program.ground (n := n) i)).results, p.Up () out := by
  constructor
  · intro typed
    obtain ⟨a,ma,r,v,eq⟩ := DeferredReceipt.checked_readback _ receipt _ typed
    obtain ⟨p,mp,model⟩ := fallback_member (n := n) i ad inside declines a ma
    exact ⟨p,mp,(model out).mpr ⟨r,v,⟨eq.1.1,eq.2.1⟩⟩⟩
  · rintro ⟨p,_,up⟩
    exact indexed_up_sound _ p () _ up

theorem actual_exact_from_receipt (i : Input s) (ad : i.Admissible)
    (inside : F (Program.ground (n := n) i)) (receipt : DeferredReceipt.checked i = true)
    (hasType : ∃ out, Declarative i out) (out : Computation) :
    Declarative i out ↔ ∃ p ∈ (run (Program.ground (n := n) i)).results, p.Up () out := by
  cases checked : C690.GroundClosure.close (raw i) with
  | none => exact receipt_image i ad inside checked receipt out
  | some closed =>
    obtain ⟨_,t⟩ := hasType
    obtain ⟨a,mem,_,_,_⟩ := DeferredReceipt.checked_readback i receipt _ t
    obtain ⟨old,hit,_⟩ := begin_member (n := n) i ad a mem
    cases h : C690.EntryPoint.beginGround (n := n) i with
    | returned xs => exact C691.Prepared.actual_return_close_exact i inside xs h closed checked out
    | _ => rw [h] at hit; exact False.elim (List.not_mem_nil hit)

theorem principal_from_minimum (i : Program s n) (v : C690.Interface.Valuation i)
    (minimum : Computation)
    (principal : ∀ out, Typed i v out ↔ Comp.le Common.model minimum out)
    (seen : ∃ p ∈ (run i).results, p.Up v minimum) :
    ∃ p ∈ (run i).results, ∀ out, Typed i v out ↔ p.Up v out := by
  obtain ⟨p,member,witness,low⟩ := seen
  refine ⟨p,member,fun out => ⟨?_,indexed_up_sound i p v out⟩⟩
  intro h
  exact ⟨witness,le_trans _ _ _ low ((principal out).mp h)⟩

end Yulang.I144.C691.InheritedGround
