import Fresh.UnionProgramProof
import Fresh.UnionReturnBridge

/-! Conservative embeddings of both earlier inputs. Equalities include
    failure, successful empty images, entry order and code. -/
namespace Fresh.Interval.UnionFlow

namespace Tail.Package
variable {n : Nat} (p : Package n) (ds : Returns.Catalog)

def asProgram : Returns.Program n where
  names := p.names
  decl i := ⟨(p.decl i).param,.tail (p.decl i).part⟩
  catalog := ds
  steps := p.steps
  fuel := p.fuel
  frames := p.frames
  roles := p.roles

theorem routes_program : (p.asProgram ds).routes = p := rfl

theorem compile_program : (p.asProgram ds).compile = p.withReturns ds := by
  have ok : (p.asProgram ds).ready = true := by
    simp [Returns.Program.ready,asProgram,Returns.Body.clients]
  rw [Returns.Program.compile,Returns.Program.resolve,ite_eq_left ok,routes_program,← p.same_image ds]
  rfl

end Tail.Package

namespace Returns.Heads.Source
variable (m : Source)

def asProgram : Program 0 where
  names := m.names
  decl i := ⟨(m.defs i).param,.value (m.defs i).body⟩
  catalog := m.catalog
  occurrences := some ⟨m.demands.sites,m.demands.table⟩
  roles := { needs := m.demands.needs }
  steps _ := []
  fuel := 0

theorem resolve_program : m.asProgram.resolve = some [] := by
  have ok : m.asProgram.ready = true := by
    simp [Program.ready,asProgram,Program.routes,Decl.vertex,Tail.Part.root]
  rw [Program.resolve,ite_eq_left ok]
  exact (UnionFlow.Module.mk m.names fun i =>
    ⟨(m.defs i).param,.read (m.defs i).param⟩).scalar_with_roles m.asProgram.roles

theorem compile_program : m.asProgram.compile = m.compile := by
  rw [Program.compile,m.resolve_program]
  rfl

theorem boot_program (jobs) : m.asProgram.boot jobs = Cells.compile m jobs := by
  rw [Program.boot,m.resolve_program]
  rfl

end Returns.Heads.Source
end Fresh.Interval.UnionFlow
