import Yulang.I143FamilyBundle689

/-! Ground the actual symbolic pair tree by assigning one shared
structural declaration table and retaining the complete pair shape.
The canonical raw AST is typed exactly like the original source under
the corresponding per-valuation interpretation of operation keys. -/
namespace Yulang.I143.C689.FamilyBundleGround
open Yulang.I143.C687
open Yulang.I143.C688
open StructuredKeys (Shape specialise)
open FamilyBundle (Scheme Authenticated)
open CommonEffectRecursiveSource (Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative infer)

def canonical (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) : Scheme n → Resolved 1
  | .leaf a => FiniteGroundFamilies.sourceBody (StructuredTable.resolve v table a.active)
  | .pair a b => .pair (canonical v table a) (canonical v table b)

def actualInput (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (a : Scheme n) : Input 1 :=
  ⟨StructuredTable.decls v table,[],canonical v table a⟩

def valuation (v : Fin n → Shape) : Fin n → Common.Ty := fun k => (v k).ty
def key (v : Fin n → Shape) (r : SymbolicCenter.Ref n) : Nat := (specialise v r).key
def principal (v : Fin n → Shape) (a : Scheme n) : Computation :=
  FamilyBundle.principal (valuation v) (key v) a

def first : Scheme n → SymbolicCenter.Ref n
  | .leaf a => a.active
  | .pair a _ => first a

theorem admissible (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (a : Scheme n) :
    (actualInput v table a).Admissible :=
  StructuredTable.admissible v table (first a)

def signs (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) : List SemanticSignature :=
  (StructuredTable.decls v table).map (CommonEffectDeclarationInterpretation.interpret Empty.elim)

theorem actual_lookup (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (r : SymbolicCenter.Ref n)
    (mem : r ∈ table) :
    (signs v table)[StructuredTable.resolve v table r]? =
      some (FixedSend.sig (key v r) (valuation v r.center)) := by
  rw [signs,List.getElem?_map,StructuredTable.resolved v table r mem]
  change some (CommonEffectDeclarationInterpretation.interpret Empty.elim
      (FixedSend.operation (key v r) (v r.center).term)) = _
  rw [FixedSend.interpret,StructuredKeys.eval_term]
  rfl

theorem numeric_tree_exact (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n))
    (t : Resolved 1) (a : Scheme n) (h : Authenticated table t a) (out : Computation) :
    Declarative (actualInput v table a) out ↔ Comp.le Common.model (principal v a) out := by
  change Typing (signs v table) [] (canonical v table a).embed out ↔ _
  induction h generalizing out with
  | @leaf body a ev =>
    have e := ev.2.2.1
    have mem : a.active ∈ table := List.mem_of_getElem? e
    exact IndexedGroundSend.lambda_exact _ _ _ _ (actual_lookup v table a.active mem) out
  | @pair l a r b _ _ ihL ihR =>
    constructor
    · intro ht
      cases ht with
      | pair lt rt above =>
        have hl := (ihL _).mp lt
        have hr := (ihR _).mp rt
        exact ⟨Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨hl.1,hr.1⟩) above.1,
          Common.rowEmpty_le _⟩
    · intro hsub
      refine .pair ((ihL _).mpr (C679.LetEta.comp_refl _)) ((ihR _).mpr (C679.LetEta.comp_refl _)) ?_
      exact ⟨hsub.1,fun _ p => p.elim False.elim False.elim⟩

theorem commutes (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a : Scheme n)
    (ok : FamilyBundle.infer table t = .ready a) (out : Computation) :
    Declarative (actualInput v table a) out ↔
      Typing (FamilyBundle.semantics table (valuation v) (key v)) [] t.embed out := by
  have auth := (FamilyBundle.infer_exact table t a).mp ok
  exact (numeric_tree_exact v table t a auth out).trans (FamilyBundle.raw_model_exact table t a auth _ _ out).symm

theorem legacy_actual_if_checked (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n))
    (t : Resolved 1) (a : Scheme n) (ok : FamilyBundle.infer table t = .ready a)
    (cert : DirectReceipt.checked (actualInput v table a) = true) :
    PipelineImage.Image (infer (actualInput v table a)) (principal v a) :=
  DirectReceipt.readback _ (admissible _ _ _) cert _
    ((numeric_tree_exact v table t a ((FamilyBundle.infer_exact table t a).mp ok) _).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C689.FamilyBundleGround
