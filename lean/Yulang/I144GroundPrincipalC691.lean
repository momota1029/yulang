import Yulang.I144LegacyReuseC691

/-! A single generated nondisjunctive clause with a non-splitting pool
has an actual principal return whenever the source has a result. -/
namespace Yulang.I144.C691.GroundPrincipal
open C690.Fragment (Program F)
open C691.DirectGround (directTest directTest_exact RawPacket)
open C691.GroundControls
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauseNormalisation (normalise)
open CommonEffectClauses (Clause)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp extend)
open Yulang.I141.C675 (eraseZeroUniversals solveClause)
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I143.C679
open LetEta (pure comp_refl)

def noSplit (c : Clause s (Option Empty)) : Bool :=
  (CommonPresenceConstraintGraph.splitAtoms
    (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack c))).pool.terms.all UniqueWorklist.noDefault

def singleClauseTest (i : Input s) : Bool :=
  match normalise (eraseZeroUniversals (raw i)) with
  | some [c] => noSplit c
  | _ => false

theorem shaped (i : Input s) (h : singleClauseTest i = true) :
    ∃ c : Clause s (Option Empty), RawPacket i [c] ∧ noSplit c = true := by
  unfold singleClauseTest at h
  cases eq : normalise (eraseZeroUniversals (raw i)) with
  | none => simp [eq] at h
  | some cs =>
    cases cs with
    | nil => simp [eq] at h
    | cons c tail =>
      cases tail with
      | nil => exact ⟨c,eq,by simpa only [eq] using h⟩
      | cons _ _ => simp [eq] at h

theorem actual_principal (i : Input s) (inside : F (Program.ground (n := n) i))
    (ad : i.Admissible) (certified : directTest i = true) (h : singleClauseTest i = true)
    (inhabited : ∃ out, Declarative i out) :
    ∃ a ∈ (run (Program.ground (n := n) i)).results, ∀ out, Declarative i out ↔ a.Up () out := by
  obtain ⟨c,norm,shape⟩ := shaped i h
  obtain ⟨cs,eq,g⟩ := (directTest_exact _).mp certified
  have alt : [c] = cs := Option.some.inj (norm.symm.trans eq)
  subst cs
  have good : CertifiedRigid.checked c = true := List.all_eq_true.mp g _ (List.mem_singleton_self _)
  obtain ⟨r,t⟩ := inhabited
  have rawModel := (Yulang.I142.C677.raw_models_exact142 i r).mpr t
  have clean := (Yulang.I141.C676.erase_zero_universals_exact (raw i) _).mpr rawModel
  obtain ⟨actual,member,model⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ norm _).mpr clean
  have pair := List.mem_singleton.mp member
  subst actual
  obtain ⟨a,mem,_,_,_⟩ := CertifiedRigid.checked_readback c good _ model
  have single := Nat.le_antisymm (UniqueWorklist.clause_small c shape) (List.length_pos_of_mem mem)
  obtain ⟨only,one⟩ := List.length_eq_one_iff.mp single
  exact PrincipalBranch.selected_principal _ inside ad [c] [c] [] norm g rfl (raw i)
    norm (Yulang.I142.C677.raw_models_exact142 i) ⟨r,t⟩ only (by simpa using one)

def lambdaWitness (e : Common.Row) : Computation :=
  (Comp.arrow Common.model (pure (.base .unit)) (pure (.base .int)),e)

theorem one_weakened (e : Common.Row) : Declarative C690.Controls.one (lambdaWitness e) := by
  exact .lam (.lit (comp_refl _)) ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩

theorem one_actual_exact (out : Computation) :
    Declarative C690.Controls.one out ↔ ∃ p ∈ (run (C690.Controls.ground C690.Controls.one)).results, p.Up () out :=
  GroundControls.certified_image C690.Controls.one (by decide) ⟨rfl,List.nodup_nil⟩ one_certificate out

theorem one_actual_principal :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.one)).results,
      ∀ out, Declarative C690.Controls.one out ↔ p.Up () out :=
  actual_principal C690.Controls.one (by decide) ⟨rfl,List.nodup_nil⟩ one_certificate rfl ⟨_,one_weakened Common.rowEmpty⟩

theorem weakened_one_actual (e : Common.Row) :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.one)).results, p.Up () (lambdaWitness e) :=
  (one_actual_exact _).mp (one_weakened e)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem strip_source_nonempty : ∃ out, Declarative C690.Controls.strip out := by
  let i := C690.Controls.strip
  let input := (Yulang.I142.C677.External.eval 1 ⟨.base .int,[17]⟩)
  let normal : Computation := LetEta.pure (.base .int)
  let arm : Computation := LetEta.pure (.base .bool)
  let after := Common.rowJoin (CommonSignedRows.commonResidual [17] input.2)
    (Common.rowJoin normal.2 arm.2)
  refine ⟨(.union normal.1 arm.1,after),?_⟩
  change Typing (Yulang.I142.C677.declaredSignatures i) (Yulang.I142.C677.declaredContext i)
    (.handler .all 0 (.var 0) (.var 0) (.lit .bool)) _
  refine .handler (input := input) (returned := normal) (operated := fun _ => arm)
    rfl rfl (.var rfl (.mono (comp_refl _))) (.var rfl (.mono (comp_refl _)))
    (fun _ => .lit (comp_refl _)) (fun _ => Common.subtype_refl _) (fun _ => Common.rowLe_refl _)

local instance (i : Input 1) : Decidable i.Admissible := C690.EntryPoint.admitted i

theorem strip_each_principal :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.strip)).results,
      ∀ out, Declarative C690.Controls.strip out ↔ p.Up () out :=
  actual_principal _ (by decide) (by decide +kernel) strip_certificate rfl strip_source_nonempty

theorem strip2_each_principal :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.strip2)).results,
      ∀ out, Declarative C690.Controls.strip2 out ↔ p.Up () out :=
  actual_principal _ (by decide) (by decide +kernel) strip2_certificate rfl
    (let ⟨r,t⟩ := strip_source_nonempty; ⟨r,(strip_model_control r).mp t⟩)

end Yulang.I144.C691.GroundPrincipal
