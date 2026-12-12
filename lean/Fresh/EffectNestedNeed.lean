import Fresh.EffectRecChain
import Yulang.RegularSchemeInference

/-! An outer variant row has symbolic terminals. Each terminal names
    a node in the same nested type graph, shared across all occurrences.
    The first two nodes are the types of primitive results and guards. -/
namespace Fresh.Effect.Branch.Regular.Nested

abbrev Ref (k : Nat) := Fin (k + 2)
abbrev Edge (k : Nat) := Yulang.NestedValueSolver.Edge (k + 2)
abbrev Order (k : Nat) := Ref k → Ref k → Prop
abbrev RowGraph (k : Nat) := Table (Form (Ref k)) (Ref k)

variable {k n : Nat}

def int : Ref k := ⟨0,by omega⟩
def bool : Ref k := ⟨1,by omega⟩

abbrev Nodes (n k : Nat) :=
  Fin k → Yulang.NestedValueSolver.Node (k + 2) (Events n)

def layout (ns : Nodes n k) : Yulang.NestedValueSolver.Graph (k + 2) (Events n) :=
  Fin.cases (.base .int) (Fin.cases (.base .bool) ns)

inductive Need (k : Nat) where
  | pass
  | fail
  | le (x y : Ref k)

def Need.Holds (le : Order k) : Need k → Prop
  | .pass => True
  | .fail => False
  | .le x y => le x y

/-- A demand may revisit the same state under a tag. Matching edges
    are conjunctive, as are constraints from different producers. -/
structure Policy (k : Nat) where
  test : Nat → Symbol (Ref k) → Need k
  edges : List (Nat × String × Nat) := []

namespace Policy

def Allows (m : Policy k) (le : Order k) (q : Nat) : Data (Ref k) → Prop
  | .int x => (m.test q (.atom x)).Holds le
  | .bit b => (m.test q (.bit b)).Holds le
  | .tag t x => (m.test q (.edge t ())).Holds le ∧
      ∀ r, (q,t,r) ∈ m.edges → m.Allows le r x

theorem local_of {m : Policy k} {le q x} (ok : m.Allows le q x) :
    (m.test q (symbol x)).Holds le := by
  cases x with
  | tag => exact ok.1
  | _ => exact ok

def below (b : Ref k) : Symbol (Ref k) → Need k
  | .atom a => .le a b
  | .bit _ => .le bool b
  | .edge _ _ => .fail

def bare (b : Ref k) : Policy k := ⟨fun _ => below b,[]⟩

def target (terminal : Nat → Option (Ref k)) (edges : List (Nat × String × Nat))
    (openTail : Nat → Bool := fun _ => false) : Policy k where
  test q h := match h with
    | .edge t _ =>
      if openTail q || edges.any (fun e => decide (e.1 = q ∧ e.2.1 = t)) then .pass else .fail
    | a => match terminal q with
      | some b => below b a
      | none => .fail
  edges := edges

theorem bare_atom (a b : Ref k) (le q) : (bare b).Allows le q (.int a) ↔ le a b := Iff.rfl

theorem joint (t : String) (a b c : Ref k) (le : Order k) (s) :
    let m := target (fun q => if q = 1 then some c else none) [(0,t,1)]
    (∀ x, (Form.tagged t (.plus (.atom a) (.atom b))).read s x → m.Allows le 0 x) ↔
      le a c ∧ le b c := by
  let m := target (fun q => if q = 1 then some c else none) [(0,t,1)]
  have once (x : Ref k) : m.Allows le 0 (.tag t (.int x)) ↔ le x c := by
    simp [m,Allows,target,below,Need.Holds]
  constructor
  · exact fun h => ⟨(once _).mp (h _ ⟨_,rfl,.inl rfl⟩),(once _).mp (h _ ⟨_,rfl,.inr rfl⟩)⟩
  · rintro h _ ⟨x,rfl,e⟩
    simp only [Form.read] at e
    rcases e with rfl|rfl
    · exact (once _).mpr h.1
    · exact (once _).mpr h.2

end Policy
end Fresh.Effect.Branch.Regular.Nested
