import Yulang.I144FamilyFrontControlsC693

/-! Preserve authored local count, argument/result annotation, key, and
extra heads. Signature locals are assigned at each request, never by a
previous solver answer. -/
namespace Yulang.I144.C693.GroundSchema
open GenericFamily (Decl semantics)
open CommonEffectDeclarationInterpretation (interpret interpretAll)
open CommonEffectRequestGeneration (Declaration Declarations)

def declaration (d : Declaration Empty) : Decl 0 :=
  ⟨d.locals,d.key,d.extra,.authored d.input,.authored d.output⟩

def schema (ds : Declarations Empty) : List (Decl 0) := ds.map declaration

theorem interpret_declaration (d : Declaration Empty) :
    (declaration d).interpret Fin.elim0 = interpret Empty.elim d := rfl

theorem interpret_schema (ds : Declarations Empty) :
    semantics (schema ds) Fin.elim0 = interpretAll Empty.elim ds := by
  simp only [semantics,schema,List.map_map,interpretAll]
  rfl

theorem schema_length (ds : Declarations Empty) : (schema ds).length = ds.length := by simp [schema]

theorem schema_zero (ds : Declarations Empty) (zero : ∀ d ∈ ds, d.locals = 0) :
    ∀ d ∈ schema ds, d.locals = 0 := by
  intro x h
  obtain ⟨d,member,eq⟩ := List.mem_map.mp h
  rw [← eq]
  exact zero d member

end Yulang.I144.C693.GroundSchema
