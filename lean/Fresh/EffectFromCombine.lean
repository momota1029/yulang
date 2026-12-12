import Fresh.EffectFromSeparate

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang
variable {k : Nat} {S : Type}

theorem agree {f g : Nodes 0 k} (h : Apart f g) (j : Ref k) :
    let x := layout f j
    let y := layout g j
    let z := layout (unionNodes f g) j
    (x ≠ .var → z = x) ∧ (y ≠ .var → z = y) ∧ (z = x ∨ z = y) := by
  cases j using Fin.cases with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl,.inl rfl⟩
  | succ j =>
    cases j using Fin.cases with
    | zero => exact ⟨fun _ => rfl,fun _ => rfl,.inl rfl⟩
    | succ i =>
      simp only [layout,Fin.cases_succ]
      rcases h i with l|r
      · simp [unionNodes,l]
      · cases e : f i <;> simp [unionNodes,e,r]

theorem realizes {f g : Nodes 0 k} (h : Apart f g) (m : Graph 0 S) (v) :
    RegularNestedModels.Realizes (layout (unionNodes f g)) m Structural.rowLe v ↔
      RegularNestedModels.Realizes (layout f) m Structural.rowLe v ∧
      RegularNestedModels.Realizes (layout g) m Structural.rowLe v := by
  constructor
  · intro ok
    constructor
    · intro i e
      have atNode := ok i
      rw [(agree h i).1 e] at atNode
      exact atNode e
    · intro i e
      have atNode := ok i
      rw [(agree h i).2.1 e] at atNode
      exact atNode e
  · rintro ⟨l,r⟩ i
    rcases (agree h i).2.2 with e|e
    · rw [e]; exact l i
    · rw [e]; exact r i

def combine (l r : Problem 0 k) : Problem 0 k where
  nodes := unionNodes l.nodes r.nodes
  batch := {
    output := r.batch.output
    rows := l.batch.rows ++ r.batch.rows
    uses := l.batch.uses ++ r.batch.uses
    base := l.batch.base ++ r.batch.base }
  focus := r.focus

theorem combined {l r : Problem 0 k} (h : Apart l.nodes r.nodes) (s) (m : Graph 0 S) (v) :
    (combine l r).Models s m v ↔ l.Models s m v ∧ r.Models s m v := by
  have rows : Satisfies (l.batch.rows ++ r.batch.rows) s ↔
      Satisfies l.batch.rows s ∧ Satisfies r.batch.rows s := by
    constructor
    · exact fun ok => ⟨fun _ _ mem => ok _ _ (List.mem_append_left _ mem),
        fun _ _ mem => ok _ _ (List.mem_append_right _ mem)⟩
    · exact fun ⟨a,b⟩ i d mem => (List.mem_append.mp mem).elim (a i d) (b i d)
  simp only [Problem.Models,combine,realizes h,Batch.Meets,rows,SatisfiesEdges,
    List.forall_mem_append]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,g,j⟩
    exact ⟨⟨a,c,e,g⟩,b,d,f,j⟩
  · rintro ⟨⟨a,c,e,g⟩,b,d,f,j⟩
    exact ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,g,j⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source
