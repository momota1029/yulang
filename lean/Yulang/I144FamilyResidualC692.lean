import Yulang.I144EscapingControlsC692

/-! Generic generated family residuals. Every center has exactly one
named captured slot, and the output slot is separate. This is a semantic
bridge to the existing independent source judgment, not a solved scheme. -/
namespace Yulang.I144.C692.FamilyResidual
open C691
open C690.Fragment (Program test)
open C690.Interface (Typed)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I143.C679.LetEta (pure)
open CommonEffectRequestGeneration (Declaration Declarations Computation)
open CommonEffectDeclarationInterpretation (interpret interpretAll)
open CommonEffectRecursiveGeneration (ContextRel generate)
open CommonEffectRecursiveExact (generate_recursive_effect_exact)
open CommonEffectFormula (Formula)
open CommonEffectRecursiveGeneration (EnvRel)
open Core.PresenceGeneration (CompTerm TyTerm extend extend_none extend_some)
open Yulang.I141.C675 (Resolved)

abbrev Names (n : Nat) := Option (Fin n)

def declaration (ref : SymbolicCenter.Ref n) : Declaration (Names n) :=
  ⟨0,ref.declaration,[],.base .unit,.var (.inl (some ref.center))⟩

def sourceTable (table : List (SymbolicCenter.Ref n)) : Declarations (Names n) :=
  table.map declaration

def assignment (v : Fin n → Common.Ty) (out : Computation) : Names n → Computation :=
  extend (fun j => pure (v j)) out

theorem interpret_declaration (v : Fin n → Common.Ty) (out : Computation)
    (ref : SymbolicCenter.Ref n) :
    interpret (assignment v out) (declaration ref) = FixedSend.sig ref.declaration (v ref.center) := rfl

theorem interpret_table (v : Fin n → Common.Ty) (out : Computation)
    (table : List (SymbolicCenter.Ref n)) :
    interpretAll (assignment v out) (sourceTable table) = SymbolicTyping.semantics table v := by
  simp only [sourceTable,interpretAll,List.map_map,SymbolicTyping.semantics,Function.comp_def,interpret_declaration]

def generated (i : SymbolicEntry.Input n) : Formula 1 (Names n) :=
  generate (sourceTable i.table) [] i.ast.embed (CompTerm.var none)

theorem source_exact (i : SymbolicEntry.Input n) (v : Fin n → Common.Ty) (out : Computation) :
    (generated i).Holds (assignment v out) ↔ Typed (Program.family (s := s) i) v out := by
  have related : ContextRel (scopes := 1) (SymbolicTyping.semantics i.table v)
      (sourceTable i.table) (assignment v out) [] [] :=
    ⟨interpret_table v out i.table,EnvRel.nil _ _⟩
  change _ ↔ CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed out
  simpa only [generated,CompTerm.eval_var,assignment,extend_none] using
    generate_recursive_effect_exact (SymbolicTyping.semantics i.table v)
      i.ast.embed [] [] (assignment v out) (CompTerm.var none) related

structure Packet (i : SymbolicEntry.Input n) where
  formula : Formula 1 (Names n)
  exact : ∀ v out, formula.Holds (assignment v out) ↔ Typed (Program.family (s := 1) i) v out

def packet (i : SymbolicEntry.Input n) : Packet i := ⟨generated i,source_exact i⟩

/-- Specialization of the stored formula. The finite closed type syntax is
an explicit valuation; no authored annotation is rewritten by this step. -/
def specializeTerm (v : Fin n → TyTerm Empty) : Names n → CompTerm (Option Empty)
  | none => CompTerm.var none
  | some j => CompTerm.pure ((v j).rename Empty.elim)

def semanticValuation (v : Fin n → TyTerm Empty) : Fin n → Common.Ty :=
  fun j => (v j).eval Common.model Empty.elim

variable {i : SymbolicEntry.Input n}
def specialize (p : Packet i) (v : Fin n → TyTerm Empty) : C690.GroundClosure.Fm 1 :=
  p.formula.subst (specializeTerm v)

theorem specialized_exact (p : Packet i) (v : Fin n → TyTerm Empty) (out : Computation) :
    (specialize p v).Holds (extend Empty.elim out) ↔
      Typed (Program.family (s := s) i) (semanticValuation v) out := by
  have eq : (fun name => (specializeTerm v name).eval Common.model (extend Empty.elim out)) =
      assignment (semanticValuation v) out := by
    funext name
    cases name with
    | none => rfl
    | some j =>
      change CompTerm.eval Common.model (extend Empty.elim out)
        (CompTerm.pure ((v j).rename Empty.elim)) = Yulang.I143.C679.LetEta.pure ((v j).eval Common.model Empty.elim)
      rw [CompTerm.eval_pure,TyTerm.eval_rename]
      have noNames : extend (Empty.elim : Empty → Computation) out ∘ Empty.elim = Empty.elim := by
        funext a
        cases a
      rw [noNames]
      rfl
  exact (Formula.holds_subst _ _ _).trans (eq ▸ p.exact (semanticValuation v) out)

end Yulang.I144.C692.FamilyResidual
