import Yulang.I143GroundCommutation689

/-! Modest outer API extension: retain the proven legacy closed path,
and add a new source-indexed alternative for the checked family
fragment. The result exposes the symbolic value and row references
before instantiation. An unsupported family input stays pending. -/
namespace Yulang.I143.C689.OuterSymbolic
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Row rowEmpty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

structure Signature (n : Nat) where
  parameter : Fin n
  result : Fin n
  latent : SymbolicFamilyRows.Occ n
  immediate : List (SymbolicFamilyRows.Occ n)

def Signature.interpret (a : Signature n) (v : Fin n → Ty) : SymbolicSendEffect.Offer :=
  ⟨v a.parameter,v a.result,SymbolicFamilyRows.instantiate v a.latent,
    SymbolicFamilyRows.image v (fun present => present ∈ a.immediate)⟩

def signature (a : SymbolicEntry.Alternative n) : Signature n :=
  ⟨a.active.center,a.active.center,⟨a.active,[0]⟩,[]⟩

structure Export (n : Nat) where
  template : Signature n
  evidence : SymbolicEntry.Alternative n

def exported (a : SymbolicEntry.Alternative n) : Export n := ⟨signature a,a⟩

inductive Request (s n : Nat) where
  | closed : Yulang.I142.C677.Input s → Request s n
  | family : SymbolicEntry.Input n → Request s n

inductive Response (s n : Nat) where
  | closed : Yulang.I141.C675.Outcome s → Response s n
  | symbolic : Export n → Response s n
  | pendingFamily : SymbolicEntry.Input n → Response s n

def infer : Request s n → Response s n
  | .closed i => .closed (Yulang.I142.C677.infer i)
  | .family i => match SymbolicEntry.infer i with
    | .symbolic a => .symbolic (exported a)
    | .deferred j => .pendingFamily j

theorem legacy_exact (i : Yulang.I142.C677.Input s) :
    infer (n := n) (.closed i) = .closed (Yulang.I142.C677.infer i) := rfl

theorem return_exact (i : SymbolicEntry.Input n) (p : Export n) :
    infer (s := s) (.family i) = .symbolic p ↔
    SymbolicEntry.infer i = .symbolic p.evidence ∧ p.template = signature p.evidence := by
  cases h : SymbolicEntry.infer i with
  | deferred j => simp only [infer,h,reduceCtorEq,false_and]
  | symbolic a =>
    constructor
    · intro yes
      have ep : exported a = p := Response.symbolic.inj (by simpa only [infer,h] using yes)
      subst p
      exact ⟨rfl,rfl⟩
    · rintro ⟨same,shape⟩
      have ha := SymbolicEntry.Outcome.symbolic.inj same
      rw [infer,h,ha]
      cases p
      simp only [exported]
      congr
      exact shape.symm

theorem same_comp (a : SymbolicEntry.Alternative n) (v : Fin n → Ty) :
    ((signature a).interpret v).numeric = a.numeric v := rfl

theorem uniform_characterisation (i : SymbolicEntry.Input n) :
    (∃ p, infer (s := s) (.family i) = .symbolic p) ↔ SymbolicTyping.Uniform i := by
  rw [← SymbolicTyping.returns_iff_uniform]
  exact ⟨fun ⟨p,h⟩ => ⟨p.evidence,((return_exact i p).mp h).1⟩,
    fun ⟨a,h⟩ => ⟨exported a,(return_exact i (exported a)).mpr ⟨h,rfl⟩⟩⟩

theorem source_scheme_exact (i : SymbolicEntry.Input n) (p : Export n)
    (h : infer (s := s) (.family i) = .symbolic p) (v : Fin n → Ty) (c : Computation) :
    SymbolicTyping.TypingAt i v c ↔ Comp.le Common.model (p.template.interpret v).numeric c := by
  obtain ⟨ret,view⟩ := (return_exact i p).mp h
  rw [view,same_comp]
  exact SymbolicTyping.exact_when_aligned _ _ ((SymbolicEntry.returned_exact _ _).mp ret) _ _

theorem same_parameter (i : SymbolicEntry.Input n) (p : Export n)
    (h : infer (s := s) (.family i) = .symbolic p) :
      p.template.parameter = p.evidence.active.center ∧
      p.template.result = p.template.parameter ∧
      p.template.latent.target = p.evidence.active ∧
      p.template.latent.weight = [0] ∧ p.template.immediate = [] := by
  obtain ⟨_,view⟩ := (return_exact i p).mp h
  rw [view]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Yulang.I143.C689.OuterSymbolic
