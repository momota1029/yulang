import Fresh.IntervalRoleSlots

/-!
One finite presentation can cover infinitely many ground receivers.
A row binds its own local variables. Its lookup equations must hold at
every substitution, including overlap with other rows. The solver can
therefore use any matching row without choosing an implementation by
looking at output types.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (Term Value eval)
open LetPoly (literal rename)

abbrev Outputs := Nat → Value → Nat → Nat → Option Value

structure Row where
  head : Term
  visible : Nat → List Nat
  field : String → Option Term
  output : Nat → Nat → Nat → Option Term

def Row.Agrees (r : Row) (ev : Method.Evidence) (out : Outputs) :=
  ∀ τ, (∀ i, r.visible i = ev.visible i (eval τ r.head)) ∧
    (∀ k, (r.field k).map (eval τ) = ev.field (eval τ r.head) k) ∧
    ∀ i j k, (r.output i j k).map (eval τ) = out i (eval τ r.head) j k

structure Catalog where
  receivers : List Value
  evidence : Method.Evidence
  output : Outputs := fun _ _ _ _ => none
  families : List Row := []
  uniform : ∀ r ∈ families, r.Agrees evidence output := by simp

namespace Catalog

def plain (receivers : List Value) (evidence : Method.Evidence) : Catalog :=
  {receivers,evidence}

def ground (c : Catalog) (u : Value) : Row :=
  ⟨literal u,fun i => c.evidence.visible i u,
    fun k => (c.evidence.field u k).map literal,
    fun i j k => (c.output i u j k).map literal⟩

def rows (c : Catalog) := c.receivers.map c.ground ++ c.families

def Covers (c : Catalog) (u : Value) :=
  u ∈ c.receivers ∨ ∃ r ∈ c.families, ∃ τ, eval τ r.head = u

theorem rows_exact (c : Catalog) (u) :
    (∃ r ∈ c.rows, ∃ τ, eval τ r.head = u) ↔ c.Covers u := by
  constructor
  · rintro ⟨r,m,τ,h⟩
    rcases List.mem_append.mp m with e | e
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp e
      rw [ground,LetPoly.eval_literal] at h
      exact .inl (h ▸ mem)
    · exact .inr ⟨_,e,τ,h⟩
  · rintro (mem | ⟨r,m,h⟩)
    · exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem mem),
        fun _ => .any,LetPoly.eval_literal _ _⟩
    · exact ⟨_,List.mem_append_right _ m,h⟩

theorem agrees (c : Catalog) {r} (m : r ∈ c.rows) : r.Agrees c.evidence c.output := by
  rcases List.mem_append.mp m with e | e
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    intro τ
    have same (x : Option Value) : (x.map literal).map (eval τ) = x := by
      cases x <;> simp [LetPoly.eval_literal]
    simp only [ground,LetPoly.eval_literal,same,implies_true,and_self]
  · exact c.uniform _ e

end Catalog

/-- A directly executable family of unary nominal heads. The variable
    of every field and output template refers to the payload. -/
structure Unary where
  names : List String
  visible : String → Nat → List Nat
  field : String → String → Option Term := fun _ _ => none
  output : String → Nat → Nat → Nat → Option Term := fun _ _ _ _ => none

namespace Unary

def evidence (f : Unary) : Method.Evidence where
  visible := fun i u => match u with
    | .app name _ => f.visible name i
    | _ => []
  field := fun u k => match u with
    | .app name a => (f.field name k).map (eval (fun _ => a))
    | _ => none

def associated (f : Unary) : Outputs := fun i u j k => match u with
  | .app name a => (f.output name i j k).map (eval (fun _ => a))
  | _ => none

def row (f : Unary) (name : String) : Row :=
  ⟨.app name (.var 0),f.visible name,
    fun k => (f.field name k).map (rename fun _ => 0),
    fun i j k => (f.output name i j k).map (rename fun _ => 0)⟩

theorem row_exact (f : Unary) (name) : (f.row name).Agrees f.evidence f.associated := by
  intro τ
  have same (x : Option Term) :
      (x.map (rename fun _ => 0)).map (eval τ) = x.map (eval (fun _ => τ 0)) := by
    cases x <;> simp [LetPoly.rename_exact,Function.comp_def]
  simp only [row,evidence,associated,eval,same,implies_true,and_self]

def catalog (f : Unary) : Catalog where
  receivers := []
  evidence := f.evidence
  output := f.associated
  families := f.names.map f.row
  uniform := by
    intro r h
    obtain ⟨name,_,rfl⟩ := List.mem_map.mp h
    exact f.row_exact name

theorem covers (f : Unary) (u : Value) :
    f.catalog.Covers u ↔ ∃ name ∈ f.names, ∃ a, u = .app name a := by
  constructor
  · rintro (absent | ⟨r,m,τ,eq⟩)
    · contradiction
    · obtain ⟨name,e,rfl⟩ := List.mem_map.mp m
      exact ⟨_,e,τ 0,eq.symm⟩
  · rintro ⟨name,e,a,rfl⟩
    exact .inr ⟨_,List.mem_map_of_mem e,fun _ => a,rfl⟩

end Unary
end Fresh.Interval.Scc.Constrained
