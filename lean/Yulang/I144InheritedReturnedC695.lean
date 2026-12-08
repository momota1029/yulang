import Yulang.I144GroundCoverageCriterionC695
import Yulang.I144LegacyReuseC691

namespace Yulang.I144.C695.CoverageCriterion
open C690.Fragment (Program F test)
open C690.Interface (Admissible Typed)
open C691 (lift)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C687
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)

theorem inherited_listed (i : Input s) (ad : Admissible (Program.ground (n := n) i))
    (inside : F (Program.ground (n := n) i)) (ok : DeferredReceipt.checked i = true) :
    PriorReturnedExact i n := by
  intro returned old v out
  constructor
  · intro typed
    cases v
    obtain ⟨a,ma,r,v,eq⟩ := DeferredReceipt.checked_readback i ok out typed
    obtain ⟨p,mem,sem⟩ := C691.InheritedGround.begin_member (n := n) i ad a ma
    have on : test (Program.ground (n := n) i) = true := inside
    have prior : C690.EntryPoint.beginGround (n := n) i = .returned returned := by
      simpa [legacy,on] using old
    rw [prior] at mem
    have up : p.Up () out := (sem out).mpr ⟨r,v,⟨eq.1.1,eq.2.1⟩⟩
    exact ⟨lift p,List.mem_map.mpr ⟨p,mem,rfl⟩,up⟩
  · rintro ⟨p,_,h⟩
    exact view_sound _ p v out h

theorem inherited_principal_of_minimum (i : Input s)
    (ad : Admissible (Program.ground (n := n) i)) (inside : F (Program.ground (n := n) i))
    (ok : DeferredReceipt.checked i = true) (minimum : Computation)
    (principal : ∀ out, Declarative i out ↔ Comp.le Common.model minimum out) :
    PriorReturnedPrincipal i n := by
  intro xs old inhab
  have m : Typed (Program.ground (n := n) i) () minimum :=
    (principal minimum).mpr (Yulang.I143.C679.LetEta.comp_refl _)
  have all := inherited_listed i ad inside ok xs old
  obtain ⟨p,member,⟨params,down⟩⟩ := (all () minimum).mp m
  refine ⟨p,member,fun v out => ⟨?_,view_sound _ p v out⟩⟩
  cases v
  intro typed
  exact ⟨params,le_trans _ _ _ down ((principal out).mp typed)⟩

theorem inherited_actual_of_checked_positive (i : Input s)
    (ad : Admissible (Program.ground (n := n) i)) (inside : F (Program.ground (n := n) i))
    (ok : DeferredReceipt.checked i = true) (positive : ∃ out, Declarative i out) :
    ∃ xs, legacy (Program.ground (n := n) i) = .returned xs ∧
      run (Program.ground (n := n) i) = .kept (.returned xs) ∧ Listed (run (Program.ground (n := n) i)) := by
  obtain ⟨out,typed⟩ := positive
  obtain ⟨a,ma,_,_,_⟩ := DeferredReceipt.checked_readback i ok out typed
  obtain ⟨p,mem,_⟩ := C691.InheritedGround.begin_member (n := n) i ad a ma
  cases old : C690.EntryPoint.beginGround (n := n) i with
  | returned xs =>
    have on : test (Program.ground (n := n) i) = true := inside
    have first : legacy (Program.ground (n := n) i) = .returned xs := by simp [legacy,on,old]
    have stayed : run (Program.ground (n := n) i) = .kept (.returned xs) := by simp [run,first,ground]
    refine ⟨xs,first,stayed,?_⟩
    rw [stayed]
    exact inherited_listed i ad inside ok xs first
  | deferred r =>
    rw [old] at mem
    exact (List.not_mem_nil mem).elim
  | rejected no =>
    rw [old] at mem
    exact (List.not_mem_nil mem).elim

end Yulang.I144.C695.CoverageCriterion
