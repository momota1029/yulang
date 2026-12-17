import Yulang.SccAlgorithm
import Yulang.SccScalarRead

/-! An arithmetic requirement may acquire a public dependency after
the component has been reduced. Retain every possible source in advance.
This does not publish a new quantifier. It keeps two distinct observations
apart even if they currently have the same lower bound. -/
namespace Yulang.UnifiedInference.SccProjection.Region

/-- Division has an associated result. Other arithmetic reuses the
carrier. Neither case depends on the operation being used at run time. -/
structure Arithmetic where
  carrier : Nat
  result : Nat
  separate : Bool

def Arithmetic.source (a : Arithmetic) := if a.separate then a.result else a.carrier

def reserve (initial : List Nat) (ops : List Arithmetic) :=
  initial ++ ops.map Arithmetic.source

/-- Three ways to install an ID. For a shared result this covers both
the fallback when no named input is found and a later derived carrier.
New labels can be introduced in any order and renamed independently. -/
inductive Source (initial : List Nat) (ops : List Arithmetic) : Nat → Prop where
  | initialName (mem : i ∈ initial) : Source initial ops i
  | shared (op : Arithmetic) (mem : op ∈ ops) (shared : op.separate = false) :
      Source initial ops op.carrier
  | associated (op : Arithmetic) (mem : op ∈ ops) (separate : op.separate = true) :
      Source initial ops op.result

variable {g : Graph} {initial : List Nat} {ops : List Arithmetic} {i : Nat}

theorem reserve_iff : i ∈ reserve initial ops ↔ Source initial ops i := by
  simp only [reserve, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨op, mem, rfl⟩)
    · exact .initialName h
    · cases eq : op.separate
      · simpa [Arithmetic.source, eq] using Source.shared (initial := initial) op mem eq
      · simpa [Arithmetic.source, eq] using Source.associated (initial := initial) op mem eq
  · intro h
    cases h with
    | initialName m => exact Or.inl m
    | shared op mem eq | associated op mem eq =>
      exact Or.inr ⟨op, mem, by simp [Arithmetic.source, eq]⟩

theorem deferred (valid : Bounded g)
    (bounds : ∀ i, Source initial ops i → i < g.size)
    {a : Array Lower} (size : a.size = g.size)
    (lowered : ∀ i, i < g.size → lower a i ≠ Lower.empty → i ∈ initial) :
    let t := algorithm g (reserve initial ops)
    ∀ entries : List (Nat × Nat), (∀ e ∈ entries, Source initial ops e.1) →
      scalar t entries a = original t entries a := by
  intro t entries produced
  apply scalar_eq (algorithm_ok valid (fun j m => bounds j (reserve_iff.mp m)))
    (fun e mem => reserve_iff.mpr (produced e mem)) size
  exact fun j h live => reserve_iff.mpr (.initialName (lowered j h live))

/-- Two nodes suffice to distinguish a late label from the source it
aliases. Querying the input must not yield a label on its consumer. -/
private def chain : Graph := #[[], [0]]
private def late : Nat × Nat := (1, 13)

private theorem no_back : ¬ Path chain 0 1 := by
  have only (i : Nat) (h : Path chain 0 i) : i = 0 := by
    induction h with
    | start => rfl
    | step _ edge ih => rw [ih] at edge; simp [next, chain] at edge
  exact fun h => Nat.one_ne_zero (only 1 h)

/-- A perfectly valid collapse for the old seed set cannot distinguish
the two reads. The direct queries have different answers. -/
theorem unreserved :
    let t : Trace := ⟨chain, [0], #[0,0], #[[],[]]⟩
    Kernel.check t = true ∧
    ids t [late] ⟨0, by decide⟩ = ids t [late] ⟨1, by decide⟩ ∧
    ¬ Path t.before 0 1 ∧ Path t.before 1 1 :=
  ⟨by decide +kernel, rfl, no_back, .start⟩

theorem reserved :
    let t := algorithm chain (reserve [0] [⟨1,1,false⟩])
    13 ∉ ids t [late] ⟨0, by decide⟩ ∧ 13 ∈ ids t [late] ⟨1, by decide⟩ := by
  intro t
  have valid : Bounded chain := by
    intro i j h
    have : i < 2 := source_lt h
    have cases2 : i = 0 ∨ i = 1 := by omega
    rcases cases2 with rfl | rfl <;> simp [chain, next] at h
    rw [h]; decide
  have ok : t.accepts := Local.accepts
    (algorithm_ok valid (ss := reserve [0] [⟨1,1,false⟩]) (by simp [reserve, Arithmetic.source, chain]))
  have reg : Registered t [late] := by
    intro e he
    cases List.mem_singleton.mp he
    exact reserve_iff.mpr (.shared ⟨1,1,false⟩ (by simp) rfl)
  rw [ids_mem ok reg, ids_mem ok reg]
  refine ⟨?_, 1, by simp [late], .start⟩
  rintro ⟨s, item, path⟩
  have eq : s = 1 := congrArg Prod.fst (List.mem_singleton.mp item)
  cases eq
  exact no_back path

end Yulang.UnifiedInference.SccProjection.Region
