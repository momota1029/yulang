import Yulang.I146RowResidualIRC698

/-! One shared-tail solver for the residual IR. It accepts a structurally
arbitrary union of formal row positions with the same subtraction mask.
Detection works on elaborated row pieces, not on program shape. -/
namespace Yulang.I146.C698.Shared.IR

open CommonEffectRequestGeneration (Computation)
open Common CommonSignedRows
open Yulang.I146.C698.Shared
open Yulang.I145.C697.Tail (allHandled)

structure Group (α : Type) where
  handled : List Nat
  ports : List α
  deriving Repr

def gather (mask : List Nat) : List (Piece α) → Option (List α)
  | [] => some []
  | ⟨.param p,keys⟩ :: rest => do
    if keys = mask then return p :: (← gather mask rest) else none
  | _ => none

def group (r : RowIR α) : Option (Group α) := do
  let pieces := flatten r
  let first ← pieces.head?
  let ports ← gather first.masked pieces
  return ⟨first.masked,ports⟩

def formalRows (ρ : α → Computation) (pos : List α) : Row := Fold (pos.map (fun p => (ρ p).2))

theorem group_pieces (mask : List Nat) (pieces : List (Piece α)) (ports : List α)
    (same : gather mask pieces = some ports) :
    pieces = ports.map (fun p => ⟨.param p,mask⟩) := by
  induction pieces generalizing ports with
  | nil => cases same; rfl
  | cons p ps ih =>
    cases p with
    | mk name keys =>
      cases name with
      | operation k => cases same
      | visible k => cases same
      | param a =>
        by_cases sameMask : keys = mask
        · subst keys
          simp only [gather,ite_true,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at same
          obtain ⟨rest,good,rfl⟩ := same
          exact congrArg (List.cons _) (ih _ good)
        · simp [gather,sameMask] at same

theorem group_exact (r : RowIR α) (chosen : Group α) (got : group r = some chosen)
    (arity : Nat) (env : α → Computation) :
    r.eval arity env = commonResidual chosen.handled (formalRows env chosen.ports) := by
  simp only [group,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨first,_,ports,ran,rfl⟩ := got
  rw [← flatten_exact arity env r,group_pieces first.masked _ _ ran]
  rw [formalRows,fold_residual]
  let rows : α → Row := fun p => (env p).2
  change Fold ((ports.map (fun p => (⟨Name.param p, first.masked⟩ : Piece α))).map (Piece.eval arity env)) =
    Fold ((ports.map rows).map (commonResidual first.masked))
  rw [List.map_map,List.map_map]
  rfl

theorem formal_bound (env : α → Computation) (positions : List α) (out : Row) :
    rowLe (formalRows env positions) out ↔ ∀ p ∈ positions, rowLe (env p).2 out := by
  induction positions with
  | nil =>
    exact ⟨fun _ _ h => (by cases h),fun _ => rowEmpty_le _⟩
  | cons p ps ih =>
    constructor
    · intro h z m
      rcases List.mem_cons.mp m with rfl|tail
      · exact fun j v => h j (.inl v)
      · exact ih.mp (fun j v => h j (.inr v)) z tail
    · intro fits j v
      exact v.elim (fits p List.mem_cons_self j)
        ((ih.mpr (fun z m => fits z (List.mem_cons_of_mem _ m))) j)

theorem solved_group_joins (r : RowIR α) (chosen : Group α) (got : group r = some chosen)
    (arity : Nat) (env : α → Computation) (arms out : Row) :
    rowLe (rowJoin (r.eval arity env) arms) out ↔
      ∃ e : Row, (∀ p ∈ chosen.ports, rowLe (env p).2 (rowJoin (allHandled chosen.handled) e))
        ∧ rowLe (rowJoin e arms) out := by
  rw [group_exact r chosen got arity env,shared_tail_with_arms]
  exact exists_congr (fun e => and_congr (formal_bound env chosen.ports _) Iff.rfl)

def groupExample : RowIR (Fin 3) :=
  .minus [71,72] (.join (.atom (.param 0)) (.join (.atom (.param 1)) (.atom (.param 2))))

def splitExample : RowIR (Fin 3) :=
  .join (.minus [71] (.atom (.param 0))) (.minus [72] (.atom (.param 1)))

#guard (group groupExample).isSome
#guard (group splitExample).isNone

end Yulang.I146.C698.Shared.IR
