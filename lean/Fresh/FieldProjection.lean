import Fresh.RigidRow
import Fresh.IntervalCenterSolver

/-! Apply an annotated field to a callback. The receiver's parameters
    have already been substituted. The remaining row parameters are
    existential at each application, universal at construction. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure Transfer (n : Nat) where
  accepts : Bound n
  emits : Bound n

namespace Transfer

def Fits (t : Transfer n) (actual limit : Events n) :=
  ∃ ε, actual ⊆ t.accepts.row ε ∧ t.emits.row ε ⊆ limit

def passes (t : Transfer n) :=
  t.accepts.params.all fun i => decide (i ∈ t.emits.params)

/-- A private input parameter can absorb every residual operation.
    With no such parameter the entire residual must escape. -/
def project (t : Transfer n) (actual : Events n) : Option (Events n) :=
  let rest := actual.filter fun o => decide (o ∉ t.accepts.fixed)
  if t.accepts.params.isEmpty && !rest.isEmpty then none
  else some (t.emits.fixed ++ if t.passes then rest else [])

private def choose (t : Transfer n) (rest : Events n) : Requests n :=
  fun i => if t.passes || decide (i ∉ t.emits.params)
    then rest.map fun o => ⟨o,[]⟩ else []

private theorem input (t : Transfer n) (actual : Events n)
    (h : t.accepts.params ≠ [] ∨ ∀ o ∈ actual, o ∈ t.accepts.fixed) :
    actual ⊆ t.accepts.row (t.choose (actual.filter fun o => decide (o ∉ t.accepts.fixed))) := by
  intro o m
  rw [Bound.member]
  by_cases hit : o ∈ t.accepts.fixed
  · exact .inl hit
  right
  have ne := h.resolve_right (fun all => hit (all _ m))
  have witness : ∃ i ∈ t.accepts.params, (t.passes || decide (i ∉ t.emits.params)) = true := by
    by_cases p : t.passes = true
    · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨i,hi,by simp [p]⟩
    · have h : t.accepts.params.all (fun i => decide (i ∈ t.emits.params)) = false :=
        Bool.eq_false_iff.mpr p
      have found := congrArg Bool.not h
      simp only [List.not_all_eq_any_not,Bool.not_false,List.any_eq_true] at found
      obtain ⟨i,hi,miss⟩ := found
      exact ⟨i,hi,by simp [miss]⟩
  obtain ⟨i,hi,pass⟩ := witness
  exact ⟨i,hi,by rw [choose,ite_eq_left pass,List.map_map]; simp [Function.comp_def,m,hit]⟩

private theorem output (t : Transfer n) (rest : Events n) :
    t.emits.row (t.choose rest) ⊆ t.emits.fixed ++ (if t.passes then rest else []) := by
  intro o m
  rcases (Bound.member ..).mp m with mem|⟨i,hi,mem⟩
  · exact List.mem_append_left _ mem
  · apply List.mem_append_right
    cases h : t.passes <;> simp [choose,h,hi,List.map_map,Function.comp_def] at mem ⊢
    exact mem

theorem project_exact (t : Transfer n) (actual limit) :
    (∃ out, t.project actual = some out ∧ out ⊆ limit) ↔ t.Fits actual limit := by
  unfold project
  dsimp only
  constructor
  · rintro ⟨out,h,ok⟩
    split at h
    · contradiction
    · rename_i yes
      cases h
      refine ⟨_,t.input actual ?_,List.Subset.trans (t.output _) ok⟩
      by_cases empty : t.accepts.params = []
      · right
        simp only [empty,List.isEmpty_nil,Bool.true_and,Bool.not_eq_true',
          Bool.not_eq_false,List.isEmpty_iff] at yes
        intro o m
        apply Decidable.byContradiction
        intro miss
        have mem : o ∈ actual.filter (fun x => decide (x ∉ t.accepts.fixed)) :=
          List.mem_filter.mpr ⟨m,decide_eq_true miss⟩
        rw [yes] at mem
        contradiction
      · exact .inl empty
  · rintro ⟨ε,inside,outside⟩
    split
    · rename_i bad
      simp only [Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at bad
      obtain ⟨empty,ne⟩ := bad
      obtain ⟨o,m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨m,miss⟩ := List.mem_filter.mp m
      have mem := (Bound.member ..).mp (inside m)
      simp [empty,of_decide_eq_true miss] at mem
    · refine ⟨_,rfl,?_⟩
      intro o m
      apply outside
      rw [Bound.member]
      rcases List.mem_append.mp m with hit|mem
      · exact .inl hit
      split at mem
      · rename_i all
        obtain ⟨m,miss⟩ := List.mem_filter.mp mem
        obtain ⟨i,hi,found⟩ := ((Bound.member ..).mp (inside m)).resolve_left
          (of_decide_eq_true miss)
        exact .inr ⟨i,of_decide_eq_true (List.all_eq_true.mp all _ hi),found⟩
      · contradiction

theorem output_size {t : Transfer n} {actual out} (eq : t.project actual = some out) :
    out.length ≤ t.emits.fixed.length + actual.length := by
  unfold project at eq
  dsimp only at eq
  split at eq
  · contradiction
  cases eq
  rw [List.length_append]
  apply Nat.add_le_add_left
  split
  · exact List.length_filter_le ..
  · exact Nat.zero_le _

open Interval

structure Arrow where
  input : Named.Term
  output : Named.Term

def Arrow.value (a : Arrow) (ρ : Named.Env) :=
  Named.Tree.arr (Named.eval ρ a.input) (Named.eval ρ a.output)

def Arrow.edges (arg expected : Arrow) : Center.System :=
  [.le expected.input arg.input, .le arg.output expected.output]

/-- No row variables occur in the value inequalities. The two edges
    can join an arbitrary ambient system before it is solved. -/
theorem principal (t : Transfer n) (arg expected : Arrow) (actual limit base d ρ) :
    (∃ out table, t.project actual = some out ∧ out ⊆ limit ∧
      Center.infer d (arg.edges expected ++ base) = some table ∧ Center.Admits d table ρ) ↔
    t.Fits actual limit ∧ Center.Le d (arg.value ρ) (expected.value ρ) ∧
      Center.Satisfies d base ρ := by
  rw [← project_exact]
  have fact := Center.principal d (arg.edges expected ++ base) ρ
  rw [show Center.Satisfies d (arg.edges expected ++ base) ρ ↔
        Center.Le d (arg.value ρ) (expected.value ρ) ∧ Center.Satisfies d base ρ by
      simp [Center.Satisfies,Arrow.edges,Arrow.value,Center.Meaning,Center.Le,and_assoc]] at fact
  rw [← fact]
  exact ⟨fun ⟨o,s,p,l,i,a⟩ => ⟨⟨o,p,l⟩,s,i,a⟩,
    fun ⟨⟨o,p,l⟩,s,i,a⟩ => ⟨o,s,p,l,i,a⟩⟩

end Transfer
end Fresh.Effect.Branch.Open
