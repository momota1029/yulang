import Fresh.EffectFromSteps

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {S : Type}

/-- The graph is unchanged by checking the supplied arguments. -/
theorem Program.compiled_nodes (p : Program) {q}
    (ok : p.compileAt empty (fresh p.count) (token p.count) = .ready q) :
    p.HasNodes (fun _ _ => True) q.nodes := by
  obtain ⟨site,e,gen⟩ := (p.compiled ..).mp ok
  obtain ⟨⟨⟨sig,act⟩,cs⟩,g,rfl⟩ := Option.map_eq_some_iff.mp e
  have h := ((p.generateAt_exact _ _ _ (fun _ _ => True) sig act).mp
    ⟨cs,g,fun _ _ => trivial⟩).1
  obtain ⟨i,_,passed⟩ := (Stage.bound ..).mp gen
  unfold checkInput at passed
  split at passed
  · contradiction
  · obtain ⟨_,_,eq⟩ := (Stage.bound ..).mp passed
    cases eq
    exact ⟨sig,h,rfl⟩

namespace Steps

def addEdges (q : Problem 0 k) (z : Ref k) (cs : List (Edge k)) : Problem 0 k :=
  {q with focus := z, batch := {q.batch with base := q.batch.base ++ cs}}

theorem add_exact (q : Problem 0 k) (z cs s) (m : Graph 0 S) (v) :
    (addEdges q z cs).Models s m v ↔ q.Models s m v ∧ SatisfiesEdges (order m v) cs := by
  simp only [addEdges,Problem.Models,Batch.Meets,SatisfiesEdges,List.forall_mem_append,
    and_assoc,and_left_comm,and_comm]

def compile (b : Steps) (q : Problem 0 k) (scope : Scope k) :
    Stage (Problem 0 k × Nat) :=
  match b.generate q.nodes scope with
  | none => .fail
  | some (slot,cs) => .ready (addEdges q slot.ty cs,slot.left)

theorem compile_exact (b : Steps) (q : Problem 0 k) (scope z n s) (m : Graph 0 S) (v) :
    (∃ out, b.compile q scope = .ready (out,n) ∧ out.focus = z ∧ out.Models s m v) ↔
      q.Models s m v ∧ b.Types q.nodes (order m v) scope ⟨z,n⟩ := by
  rw [compile,← exact,Build.Yields]
  cases gen : b.generate q.nodes scope with
  | none => simp
  | some pair =>
    obtain ⟨⟨t,left⟩,cs⟩ := pair
    simp only [Stage.ready.injEq,Prod.mk.injEq,Option.some.injEq,Slot.mk.injEq]
    constructor
    · rintro ⟨_,⟨rfl,rfl⟩,rfl,h⟩
      obtain ⟨a,d⟩ := (add_exact ..).mp h
      exact ⟨a,cs,⟨⟨rfl,rfl⟩,rfl⟩,d⟩
    · rintro ⟨a,_,⟨⟨rfl,rfl⟩,rfl⟩,d⟩
      exact ⟨_,⟨rfl,rfl⟩,rfl,(add_exact ..).mpr ⟨a,d⟩⟩

end Steps
end Fresh.Effect.Branch.Regular.Nested.Args.Source
