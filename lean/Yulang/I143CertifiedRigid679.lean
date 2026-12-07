import Yulang.I143MultiRigidTrial679
import Yulang.I143DirectRecovery678

/-! Additional exact readback certificates for **existing** worklist paths.
A record/default head must have the actual matching width atom in the same
normalized clause; this is not an assumed property of a model or a solver
answer. Unsupported endpoint grammar still fails this certificate. -/
namespace Yulang.I143.C679.CertifiedRigid

open Yulang.I142.C677 (Input infer raw Declarative)
open Yulang.I141.C675 (Alternative eraseZeroUniversals solveClause)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectPackedClauses (typeAtoms pack)
open Core.PresenceGeneration (TyTerm extend)
open PresenceNormalForm (Atom)
open PresenceGeneratedWidth (widthTail WidthAtoms)
open PresenceGeneratedChildGrammar (lower upper GoodAtoms)

variable {scopes n : Nat}
local notation "Packed" => List (Atom (Fin n))

def grammarFor : Atom (Fin n) → Bool
  | .tyLe a b => lower a && upper b
  | .rowLe _ _ => true

def hasWidth (tail : TyTerm (Fin n)) (atoms : Packed) : Bool :=
  atoms.any fun
    | .tyLe a .emptyRecord => decide (a = tail)
    | _ => false

theorem hasWidth_exact (tail : TyTerm (Fin n)) (atoms : Packed) :
    hasWidth tail atoms = true ↔ .tyLe tail .emptyRecord ∈ atoms := by
  rw [hasWidth,List.any_eq_true]
  constructor
  · rintro ⟨a,found,yes⟩
    split at yes
    next first =>
      obtain rfl := of_decide_eq_true yes
      exact found
    next => contradiction
  · intro found
    exact ⟨.tyLe tail .emptyRecord,found,by simp⟩

def widthFor (atoms : Packed) : Atom (Fin n) → Bool
  | .tyLe a _ =>
    match widthTail a with
    | none => true
    | some t => hasWidth t atoms
  | .rowLe _ _ => true

def accepted (atoms : Packed) : Bool :=
  atoms.all grammarFor && atoms.all (widthFor atoms)

theorem accepted_exact (atoms : Packed) :
    accepted atoms = true ↔ GoodAtoms atoms ∧ WidthAtoms atoms := by
  rw [accepted, Bool.and_eq_true_iff]
  constructor
  · rintro ⟨ht,hw⟩
    refine ⟨?_,?_⟩
    · intro a ha
      have h := List.all_eq_true.mp ht a ha
      cases a with
      | tyLe a b => exact Bool.and_eq_true_iff.mp h
      | rowLe => trivial
    · intro a b mem t ht
      have h := List.all_eq_true.mp hw (.tyLe a b) mem
      simpa only [widthFor,ht,hasWidth_exact] using h
  · rintro ⟨grammar,width⟩
    refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
    · intro a ha
      cases a with
      | tyLe a b => exact Bool.and_eq_true_iff.mpr (grammar _ ha)
      | rowLe => rfl
    · intro a ha
      cases a with
      | tyLe a b =>
        simp only [widthFor]
        split
        next => rfl
        next t ht => exact (hasWidth_exact _ _).mpr (width a b ha t ht)
      | rowLe => rfl

def checked (c : Clause scopes (Option Empty)) : Bool :=
  Yulang.I143.C678.NoRigid.clauseCheck c || accepted (typeAtoms (pack c))

theorem checked_readback (clause : Clause scopes (Option Empty))
    (okay : checked clause = true) (result : Computation)
    (held : clause.Satisfiable (extend Empty.elim result)) :
    ∃ a ∈ solveClause clause, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) result := by
  rcases Bool.or_eq_true_iff.mp okay with no | grammar
  · exact Yulang.I143.C678.NoRigid.solveClause_recovers _ _ held no
  · obtain ⟨g,w⟩ := (accepted_exact _).mp grammar
    exact Yulang.I143.C678.ClauseRecovery.solveClause_recovers_normal _ _ held g w

/-- Exactly the direct clauses the frozen inference chose, including
record-width or permitted rigid decompositions. -/
theorem direct_readback (i : Input scopes) (ok : i.Admissible)
    (cs : List (Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (eraseZeroUniversals (raw i)) = some cs)
    (certificate : cs.all checked = true) (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (infer i).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have model := (Yulang.I141.C676.erase_zero_universals_exact (raw i) (extend Empty.elim out)).mpr
    ((Yulang.I142.C677.raw_models_exact142 i out).mpr typed)
  obtain ⟨c,mem,held⟩ :=
    (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mpr model
  obtain ⟨a,found,rows,values,eq⟩ := checked_readback c (List.all_eq_true.mp certificate c mem) out held
  rw [Yulang.I143.C678.DirectRecovery.infer_direct_members _ ok.1 ok.2 _ normal]
  exact ⟨a,List.mem_flatMap.mpr ⟨c,mem,found⟩,rows,values,eq⟩

/-- Deferred path, using the very same compact clauses and returned
alternatives as the published C679 entry. -/
theorem resumed_readback (i : Input scopes)
    (raw : CommonEffectFormula.Formula scopes (Option Empty)) (pending : infer i = .deferred raw)
    (cs : List (Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (MultiRigidTrial.prepare raw) = some cs)
    (certificate : (cs.map DenseClauses.compact).all checked = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ a ∈ (MultiRigidTrial.resume i).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out := by
  have model := (MultiRigidTrial.prepare_exact raw out).mpr
    ((Yulang.I143.C678.actualDeferred_exact i raw pending out).mpr typed)
  obtain ⟨c,mem,held⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mpr model
  have hc : DenseClauses.compact c ∈ cs.map DenseClauses.compact := List.mem_map.mpr ⟨c,mem,rfl⟩
  obtain ⟨a,found,rows,values,eq⟩ := checked_readback _ (List.all_eq_true.mp certificate _ hc) out
    ((DenseClauses.compact_exact _ _).mpr held)
  rw [MultiRigidTrial.normal_members i raw pending cs normal]
  exact ⟨a,List.mem_flatMap.mpr ⟨DenseClauses.compact c,hc,found⟩,rows,values,eq⟩

end Yulang.I143.C679.CertifiedRigid
