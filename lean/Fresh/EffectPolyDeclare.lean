import Fresh.EffectPolyRuntime

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}

def seed (nodes : Nodes 0 k) (t : Ref k) (cs : List (Edge k)) : Problem 0 k :=
  ⟨nodes,{output := .zero,base := cs},t⟩

theorem seed_exact (ns : Nodes 0 k) (t cs s) (m : Graph 0 S) (v) :
    (seed ns t cs).Models s m v ↔
      RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
      SatisfiesEdges (order m v) cs := by
  constructor
  · exact fun ⟨r,_,h,_⟩ => ⟨r,h⟩
  · exact fun ⟨r,h⟩ => ⟨r,fun _ _ bad => by contradiction,h,fun _ bad => by contradiction⟩

def checked (sig : Signature k) (cs : List (Edge k)) : Option (Problem 0 k) :=
  (translate (sig.params.flatMap Param.check)).map fun ds =>
    seed sig.fn.nodes sig.fn.root (cs ++ ds)

namespace Lambda
variable (f : Lambda) (Γ : Context k) (a : Slots k f.count)

/-- The definition gets one independent checking bank even when unused.
    There is no manufactured application to an arbitrary dummy value. -/
def declare : Option (Problem 0 k) :=
  Option.bind (defineFn f.positional f.body Γ f.params a) fun (sig,cs) => checked sig cs

theorem declare_owned {q} (ok : f.declare Γ a = some q) : Owned a q.nodes := by
  obtain ⟨⟨sig,cs⟩,eq,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ((define_exact (fun _ _ => True) ..).mp ⟨cs,eq,fun _ _ => trivial⟩).owned

theorem declare_exact (s) (m : Graph 0 S) (v) :
    (∃ q, f.declare Γ a = some q ∧ q.Models s m v) ↔ f.Valid Γ a m v := by
  have valid (sig : Signature k) :
      (∃ ds, translate (sig.params.flatMap Param.check) = some ds ∧
        SatisfiesEdges (order m v) ds) ↔ ∀ p ∈ sig.params, p.Decl (order m v) := by
    simp only [translate_exact,List.forall_mem_flatMap,Param.check_exact]
  constructor
  · rintro ⟨q,ok,sat⟩
    obtain ⟨⟨sig,cs⟩,eq,found⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ds,pass,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨real,both⟩ := (seed_exact ..).mp sat
    obtain ⟨l,r⟩ := List.forall_mem_append.mp both
    exact ⟨sig,(define_exact ..).mp ⟨cs,eq,l⟩,real,(valid sig).mp ⟨ds,pass,r⟩⟩
  · rintro ⟨sig,h,real,good⟩
    obtain ⟨cs,eq,l⟩ := (define_exact ..).mpr h
    obtain ⟨ds,pass,r⟩ := (valid sig).mpr good
    refine ⟨_,Option.bind_eq_some_iff.mpr ⟨(sig,cs),eq,
      Option.map_eq_some_iff.mpr ⟨ds,pass,rfl⟩⟩,?_⟩
    exact (seed_exact ..).mpr ⟨real,List.forall_mem_append.mpr ⟨l,r⟩⟩

end Lambda
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
