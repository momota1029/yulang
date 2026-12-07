import Yulang.I143RowSchemeImage686

namespace Yulang.I143.C686.PackedRowFixture
open Common (Row)
open CommonEffectRequestGeneration (Computation)
open CommonEffectClauses (Atom All)
open CommonEffectPackedClauses (compile_exact compile_reflects Models solve typeAtoms)
open DisjointRows (Disjoint)
open RowBoundaryActual (executableLeft executableRight)

def atoms : List (Atom 0 (Fin 2)) := [.tyLe executableLeft executableRight]

theorem all_exact (env : Fin 2 → Computation) :
    All env atoms ↔ Disjoint (env 0).2 (env 1).2 := by
  exact (show All env atoms ↔
    Common.Subtype (executableLeft.eval Common.model env) (executableRight.eval Common.model env) by
    simp [atoms,All,Atom.Holds]).trans (RowBoundaryActual.retained_type_atom env)

def rows (A B : Row) : Fin 2 → Row := Fin.cases A (fun _ => B)

theorem graph_exact (r : Fin 2 → Row) :
    (∃ v, Models atoms r v) ↔ Disjoint (r 0) (r 1) := by
  constructor
  · rintro ⟨v,m⟩
    exact (all_exact _).mp (compile_reflects atoms r v m)
  · intro disjoint
    let env : Fin 2 → Computation := fun i => (.top,r i)
    have source : All env atoms := (all_exact env).mpr disjoint
    obtain ⟨v,m,_⟩ := (compile_exact atoms env).mp source
    exact ⟨v,m⟩

/-- If both production preconditions held, the actual finite list of
row/value schemes would completely project the two rows. The current
row scheme images cannot do so. -/
theorem no_gate_for (atoms : List (Atom 0 (Fin 2)))
    (graph_exact : ∀ r : Fin 2 → Row, (∃ v, Models atoms r v) ↔ Disjoint (r 0) (r 1)) :
    ¬ (PresenceGeneratedChildGrammar.GoodAtoms (typeAtoms atoms) ∧
      PresenceGeneratedWidth.WidthAtoms (typeAtoms atoms)) := by
  rintro ⟨good,width⟩
  let menu := (solve atoms).map (fun x => x.rows)
  apply RowSchemeImage.no_finite_row_schemes menu 0 1
  intro A B
  constructor
  · intro d
    have has : ∃ v, Models atoms (rows A B) v := (graph_exact _).mpr d
    obtain ⟨v,model⟩ := has
    obtain ⟨scheme,m,ps,vs,exactRows,_⟩ :=
      (CommonEffectPackedClauses.solve_all_instances_exact atoms good width _ _).mp model
    refine ⟨scheme.rows,List.mem_map.mpr ⟨scheme,m,rfl⟩,ps,?_⟩
    exact ⟨congrFun exactRows 0,congrFun exactRows 1⟩
  · rintro ⟨p,found,ps,ha,hb⟩
    obtain ⟨scheme,m,rfl⟩ := List.mem_map.mp found
    let vals : scheme.ValueParameters := (fun _ => .top,fun _ => .top)
    have model := CommonEffectPackedClauses.all_parameters_models atoms scheme m ps vals
    have exact := (graph_exact _).mp ⟨_,model⟩
    change Disjoint (scheme.rows.instantiate ps 0) (scheme.rows.instantiate ps 1) at exact
    rw [ha,hb] at exact
    exact exact

theorem no_simultaneous_gate :
    ¬ (PresenceGeneratedChildGrammar.GoodAtoms (typeAtoms atoms) ∧
      PresenceGeneratedWidth.WidthAtoms (typeAtoms atoms)) :=
  no_gate_for atoms graph_exact

end Yulang.I143.C686.PackedRowFixture
