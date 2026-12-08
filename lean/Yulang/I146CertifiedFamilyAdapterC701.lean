import Yulang.I146SharedCallbackMembershipC701

/-! Plug any independently certified family syntax into the existing
residual composition. There is one family data-first checked emitter;
the Boolean predicates are certificate domains, not producer selectors. -/
namespace Yulang.I146.C701.FamilyData

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Scheme Valuation Typed)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I146.C700.Certified

structure Certificate where
  accepts : ∀ {n}, SymbolicEntry.Input n → Bool
  complete : ∀ {n} (i : SymbolicEntry.Input n), accepts i = true → FamilyExact i

def acceptsInput (c : Certificate) : Program s n → Bool
  | .ground _ => false
  | .family i => c.accepts i

def certificateScheme (c : Certificate) : ∀ {s n} (i : Program s n), acceptsInput c i = true → Scheme i
  | _,_,.ground _,impossible => False.elim (by cases impossible)
  | _,_,.family i,inside =>
    match seen : dataFirst (.family (s := 1) i) with
    | some r => indexedScheme i r (by
        obtain ⟨q,got,examples⟩ := c.complete i inside
        have same := Option.some.inj (got.symm.trans seen)
        subst q
        exact examples)
    | none => False.elim (by
        obtain ⟨_,got,_⟩ := c.complete i inside
        rw [seen] at got
        cases got)

theorem certificate_exposes_exact_scheme (c : Certificate) (i : Program s n)
    (h : acceptsInput c i = true) (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (certificateScheme c i h).Up v out := by
  cases i with
  | ground x => cases h
  | family x =>
    obtain ⟨r,got,all⟩ := c.complete x h
    simp only [certificateScheme]
    split
    · rename_i chosen here
      have same := Option.some.inj (here.symm.trans got)
      subst chosen
      exact indexed_scheme_exact x r all v out
    · rename_i no
      rw [no] at got
      cases got

def toLayer (c : Certificate) : Layer :=
  ⟨acceptsInput c,certificateScheme c,certificate_exposes_exact_scheme c⟩

def callbackCertificate : Certificate :=
  ⟨Yulang.I146.C701.Callback.membership,Yulang.I146.C701.Callback.membership_implies_actual_checked⟩

def expandedSlices : Layer := combine certifiedSlices (toLayer callbackCertificate)

end Yulang.I146.C701.FamilyData
