import Fresh.EffectArgsInfer

/-! A delayed call may use a later answer for the surrounding
    constraints. Only mutual comparisons with a constructor identify
    a shape. A one-sided bound alone does not settle this test. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args
open Yulang

variable {n k : Nat} {S : Type}
abbrev Tail (k : Nat) := Ref k → Nat → Ref k

def witness (ns : Nodes n k) (a : Answer n k) (tail : Tail k) (x : Ref k) :=
  letI _pairMem (i : Edge k) (cs : List (Edge k)) := FiniteWorklist.decideMember i cs
  a.types.cache.find? fun e =>
    decide (e.1 = x ∧ (e.2,x) ∈ a.types.cache) && (inspect ns tail e.2).kind.isSome

theorem cached {p : Problem n k} {a} (ok : p.infer = some a)
    {m : Graph n S} {v s} (mdl : p.Models s m v) : SatisfiesEdges (order m v) a.types.cache := by
  obtain ⟨cs,cache,h,solved,rfl⟩ := p.solved ok
  obtain ⟨rfl,_⟩ := (NestedValueSolver.solve_some_iff ..).mp solved
  exact (RegularNestedModels.saturate_preserves Structural.rowLe row_refl row_trans
    _ _ _ _ ((p.model_iff h _ _).mpr ⟨s,mdl⟩)).2

theorem witness_sound {p : Problem n k} {a} (ok : p.infer = some a)
    {tail x e} (found : witness p.nodes a tail x = some e)
    {m : Graph n S} {v s} (mdl : p.Models s m v) :
    order m v x e.2 ∧ order m v e.2 x ∧ (inspect p.nodes tail e.2).kind.isSome = true := by
  unfold witness at found
  have mem := List.mem_of_find?_eq_some found
  have facts := List.find?_some found
  obtain ⟨h,b⟩ := Bool.and_eq_true _ _ |>.mp facts
  obtain ⟨rfl,l⟩ := of_decide_eq_true h
  exact ⟨cached ok mdl _ mem,cached ok mdl _ l,b⟩

namespace Site

variable (c : Site n k)

def learn (a : Answer n k) (tail : Tail k) : Site n k :=
  { c with view := fun x =>
    match c.view x with
    | .unknown =>
      match witness c.body.nodes a tail x with
      | some e => inspect c.body.nodes tail e.2
      | none => .unknown
    | known => known }

theorem preserved (a tail x) :
    Refines ((c.learn a tail).view x).kind (c.view x).kind := by
  unfold learn
  cases h : c.view x <;> simp [Refines,h,View.kind]

theorem resume {a : Answer n k} (ok : c.body.infer = some a) (tail x)
    (unknown : c.view x = .unknown) (b)
    (known : ((c.learn a tail).view x).kind = some b) :
    ∃ y, (inspect c.body.nodes tail y).kind = some b ∧
      ∀ (T : Type) (m : Graph n T) (v : Ref k → T) (s : Env (Ref k)),
        c.body.Models s m v → order m v x y ∧ order m v y x := by
  simp only [learn,unknown] at known
  cases h : witness c.body.nodes a tail x with
  | none => simp [h,View.kind] at known
  | some e =>
    refine ⟨e.2,by simpa [h] using known,?_⟩
    intro T m v s mdl
    obtain ⟨l,r,_⟩ := witness_sound ok h mdl
    exact ⟨l,r⟩

end Site
end Fresh.Effect.Branch.Regular.Nested.Args
