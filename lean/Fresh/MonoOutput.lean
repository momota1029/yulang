import Fresh.MonoClient

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-- A closed executable package. The generated recursive table is
    monomorphic. The calling fragment retains its existing lexical
    closures and the typed operation tree for handlers. -/
structure Program where
  functions : Functions
  body : Client functions
  captured : Store
  code : Table

def Program.run (p : Program) (depth : Nat) :=
  p.body.run (eval p.code depth) p.captured (Poly.frame p.captured)

def generate (e : Rec.Module) (r : Result e.block.size) : Option Program :=
  (lower e.body r.route).map fun c =>
    ⟨e.fns,c,e.captured,assemble e.defs r.group.plan⟩

variable {e : Rec.Module} {r : Result e.block.size} {p : Program}

theorem generated (mem : r ∈ e.block.infer) : ∃ p, generate e r = some p := by
  obtain ⟨c,h⟩ := lowers (b := e.body) ((e.block.inferred _).mp mem).2.1
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨c,h,rfl⟩⟩

theorem generate_eq (mem : r ∈ e.block.infer) (out : generate e r = some p) (depth) :
    p.run depth = e.run r depth := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp out
  have res := Link.Block.resolved mem
  have allowed := ((Link.Block.captures mem _).mp (e.block.witnessed mem)).2
  rw [Program.run,lower_eq h]
  apply e.block.specialize_eq mem (e.defs.respects res depth _ _ _ _)
  intro i sig hit w arg
  exact export_eq res (allowed _ hit) depth w arg

theorem execution (mem : r ∈ e.infer) (out : generate e r = some p) (depth) :
    p.run depth = e.run r depth := by
  rw [Rec.Module.infer,Link.Block.pruned_eq] at mem
  exact generate_eq mem out depth

theorem safe (mem : r ∈ e.infer) (out : generate e r = some p) (depth) :
    Joint.Bounded r.report.ops (Post r.report.Supports) (p.run depth) := by
  rw [execution mem out]
  exact e.safe mem depth

theorem checked {cs mask} (mem : r ∈ e.check cs mask) :
    ∃ p, generate e r = some p ∧ ∀ depth, p.run depth = e.run r depth := by
  obtain ⟨_,_,a,hit,rfl⟩ := (e.block.checked ..).mp mem
  obtain ⟨p,out⟩ := generated hit
  exact ⟨p,out,generate_eq (e := e) (r := a) hit out⟩

theorem closed {cs} (mem : r ∈ e.check cs (.only [])) (out : generate e r = some p)
    (depth) :
    ∃ v, Joint.handleAll (p.run depth) (cs.map Joint.Catcher.arm) = .done v ∧
      Post r.report.Supports v ∧
      ∀ {n : Nat} (z : Effect.Zone n) (i : Fin n),
        Joint.under z i (Joint.trace z (p.run depth)) cs = .ret (some v) := by
  obtain ⟨_,h,eq⟩ := checked mem
  cases h.symm.trans out
  rw [eq]
  exact e.closed mem depth

end Fresh.Mono
