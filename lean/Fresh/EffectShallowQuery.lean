import Fresh.EffectShallowSolve

/-! A matched call with no annotation on the continuation result or
    the arm result. Both slots remain open for subsequent constraints.
    The operation-local slot is distinct from both. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)
open Scc.Constrained (after lt_after)

structure Query where
  call : Site
  outer : List Nat := []

namespace Query
variable (q : Query)

def used (i : Inputs) :=
  q.outer ++ q.call.make.typeNames ++ q.call.rest.typeNames ++ q.call.body.typeNames ++
    (StateProblem.mk ⟨[],[]⟩ i.base i.reserved).names

def resumed (i : Inputs) := after (q.used i)
def answer (i : Inputs) := q.resumed i + 1

def fill (i : Inputs) : Invocation where
  call := q.call
  resumed := .var (q.resumed i)
  answer := .var (q.answer i)
  outer := q.resumed i :: q.answer i :: q.outer

def localId (i : Inputs) := (q.fill i).localId i

theorem fresh {i j} (m : j ∈ q.used i) : j < q.resumed i := lt_after m

theorem order (i) : q.resumed i < q.answer i ∧ q.answer i < q.localId i := by
  refine ⟨Nat.lt_succ_self _,(q.fill i).fresh i ?_⟩
  simp [Invocation.names,fill]

def locals (i) := [q.resumed i,q.answer i,q.localId i]

theorem distinct (i) : (q.locals i).Nodup := by
  obtain ⟨l,h⟩ := q.order i
  simp [locals,Nat.ne_of_lt l,Nat.ne_of_lt h,Nat.ne_of_lt (Nat.lt_trans l h)]

theorem preserves {i j} (m : j ∈ q.used i) : j ∉ q.locals i := by
  obtain ⟨l,h⟩ := q.order i
  have a := q.fresh m
  simp [locals,Nat.ne_of_lt a,Nat.ne_of_lt (Nat.lt_trans a l),
    Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans a l) h)]

def continuation (i : Inputs) : Named.Term :=
  let α := Named.Tree.var (q.localId i)
  .arr (.arr α α) (.var (q.resumed i))

theorem continuation_type (i) (ρ : Substitution) (x) :
    Named.eval (Parametric.vary ρ (q.localId i) x) (q.continuation i) =
      .arr (.arr x x) (ρ (q.resumed i)) := by
  obtain ⟨l,h⟩ := q.order i
  simp [continuation,Named.eval,Parametric.vary,Nat.ne_of_lt (Nat.lt_trans l h)]

def solve (i : Inputs) (o : Outer) (v : Center.Declarations) :=
  (q.fill i).solve i o v

/-- Fix the outer variables and proposed types of the two results
    and storage. Only the caller may choose an instance of α. -/
def Typing (i o v) (ρ : Substitution) (r a t : Named.Value) :=
  ∃ τ, (∀ j, j ∉ q.locals i → τ j = ρ j) ∧ τ (q.resumed i) = r ∧ τ (q.answer i) = a ∧
    (q.fill i).Eligible i o v τ t

def Describes (i) (ans : Answer .atom) (v) (ρ : Substitution) (r a t : Named.Value) :=
  ∃ σ, (∀ j, j ∉ q.locals i → j ≠ ans.center → σ j = ρ j) ∧
    σ (q.resumed i) = r ∧ σ (q.answer i) = a ∧ σ ans.center = t ∧ Center.Admits v ans.table σ

theorem principal (i o v ρ r a t) :
    (∃ ans, q.solve i o v = some ans ∧ q.Describes i ans v ρ r a t) ↔
      q.Typing i o v ρ r a t := by
  constructor
  · rintro ⟨ans,ok,σ,agree,er,ea,et,adm⟩
    obtain ⟨l,h⟩ := q.order i
    have later : q.localId i < ans.center := (q.fill i).later ok
    have high := Nat.lt_trans h later
    refine ⟨fun j => if j = ans.center then ρ j else σ j,?_,?_,?_,
      ((q.fill i).solve_principal ..).mp ⟨ans,ok,σ,fun _ ne => (ite_eq_right ne).symm,et,adm⟩⟩
    · intro j mem
      by_cases e : j = ans.center <;> simp [e,agree j mem]
    · exact (ite_eq_right (Nat.ne_of_lt (Nat.lt_trans l high))).trans er
    · exact (ite_eq_right (Nat.ne_of_lt high)).trans ea
  · rintro ⟨τ,agree,er,ea,typed⟩
    obtain ⟨ans,ok,σ,old,et,adm⟩ := ((q.fill i).solve_principal ..).mpr typed
    obtain ⟨l,h⟩ := q.order i
    have high := Nat.lt_trans h ((q.fill i).later ok)
    exact ⟨ans,ok,σ,fun j mem ne => (old j ne).trans (agree j mem),
      (old _ (Nat.ne_of_lt (Nat.lt_trans l high))).trans er,
      (old _ (Nat.ne_of_lt high)).trans ea,et,adm⟩

end Query
end Fresh.Effect.Shallow
