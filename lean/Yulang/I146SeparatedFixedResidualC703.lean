import Yulang.I146PerPortMaskSoundnessC703

/-! Partition actual flattened row pieces by name, not by source
shape, type guesses or residual solver results. Raw fixed operations
keep their existing interpretation at each arity. -/
namespace Yulang.I146.C703.Masks.Fixed

open Common (Row rowJoin rowEmpty rowLe)
open Core.PresenceGeneration (RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Emitter (join_empty_left join_empty_right)
open Yulang.I146.C698.Shared (Name decode)
open Yulang.I146.C698.Shared.IR

def partition : List (Piece α) → List (Entry α) × List (Piece α)
  | [] => ([],[])
  | ⟨.param p,mask⟩::ps =>
    let (xs,fs) := partition ps
    ((p,mask)::xs,fs)
  | x::ps =>
    let (xs,fs) := partition ps
    (xs,x::fs)

def RealFixed : Name α → Prop
  | .param _ => False
  | _ => True

def fixedRows (arity : Nat) (env : α → Computation) (ps : List (Piece α)) : Row :=
  Fold (ps.map (Piece.eval arity env))

theorem partition_preserves_every_named_row
    (ps : List (Piece α)) (arity : Nat) (env : α → Computation) :
    let pair := partition ps
    fixedRows arity env ps = rowJoin (rows env pair.1) (fixedRows arity env pair.2) := by
  induction ps with
  | nil => exact (join_empty_left rowEmpty).symm
  | cons a ps ih =>
    obtain ⟨k,mask⟩ := a
    let ps' := partition ps
    cases k with
    | param q =>
      change rowJoin (CommonSignedRows.commonResidual mask (env q).2) (fixedRows arity env ps) =
        rowJoin (rowJoin (CommonSignedRows.commonResidual mask (env q).2) (rows env ps'.1))
          (fixedRows arity env ps'.2)
      rw [ih]
      exact funext fun occ => propext or_assoc.symm
    | operation d =>
      let x : Piece α := ⟨.operation d,mask⟩
      change rowJoin (x.eval arity env) (fixedRows arity env ps) =
        rowJoin (rows env ps'.1) (rowJoin (x.eval arity env) (fixedRows arity env ps'.2))
      rw [ih]
      exact funext fun occ => propext (or_left_comm)
    | visible d =>
      let x : Piece α := ⟨.visible d,mask⟩
      change rowJoin (x.eval arity env) (fixedRows arity env ps) =
        rowJoin (rows env ps'.1) (rowJoin (x.eval arity env) (fixedRows arity env ps'.2))
      rw [ih]
      exact funext fun occ => propext (or_left_comm)

theorem the_fixed_side_reads_no_assignment_port (ps : List (Piece α)) :
    ∀ q ∈ (partition ps).2, RealFixed q.atom := by
  induction ps with
  | nil => intro _ no; cases no
  | cons a ps ih =>
    obtain ⟨k,m⟩ := a
    cases k with
    | param _ => exact ih
    | operation _ =>
      intro q mem
      rcases List.mem_cons.mp mem with rfl | rest
      · trivial
      · exact ih q rest
    | visible _ =>
      intro q mem
      rcases List.mem_cons.mp mem with rfl | rest
      · trivial
      · exact ih q rest

theorem evaluating_fixed_pieces_is_independent_of_parameter_values
    (ps : List (Piece α)) (known : ∀ q ∈ ps, RealFixed q.atom)
    (s : Nat) (a b : α → Computation) :
    fixedRows s a ps = fixedRows s b ps := by
  apply congrArg Fold
  apply List.map_congr_left
  intro q mem
  have fixed := known q mem
  obtain ⟨k,m⟩ := q
  cases k with
  | param _ => cases fixed
  | operation _ | visible _ => rfl

theorem rendering_fixed_side_is_total
    (ps : List (Piece α)) (known : ∀ q ∈ ps, RealFixed q.atom) :
    ∃ t : RowTerm (Name α), renderPieces ps = some t := by
  induction ps with
  | nil => exact ⟨.empty,rfl⟩
  | cons a rest ih =>
    obtain ⟨row,found⟩ := ih (fun q h => known q (List.mem_cons_of_mem _ h))
    have got := known a List.mem_cons_self
    obtain ⟨k,m⟩ := a
    cases k with
    | param _ => cases got
    | operation d =>
      by_cases belongs : d ∈ m
      · exact ⟨.join .empty row,by simp [renderPieces,Piece.read,belongs,found]⟩
      · exact ⟨.join (.var (.operation d)) row,by simp [renderPieces,Piece.read,belongs,found]⟩
    | visible d =>
      by_cases belongs : d ∈ m
      · exact ⟨.join .empty row,by simp [renderPieces,Piece.read,belongs,found]⟩
      · exact ⟨.join (.var (.visible d)) row,by simp [renderPieces,Piece.read,belongs,found]⟩

theorem real_ir_is_exactly_fixed_readback_plus_formal_residual
    (r : RowIR α) (fixed : RowTerm (Name α))
    (got : renderPieces (partition (flatten r)).2 = some fixed)
    (arity : Nat) (env : α → Computation) :
    r.eval arity env =
      rowJoin (rows env (partition (flatten r)).1) (fixed.eval Common.model (decode arity env)) := by
  rw [← flatten_exact arity env r]
  change fixedRows arity env (flatten r) = _
  rw [partition_preserves_every_named_row]
  have eq := render_pieces_exact arity env _ fixed got
  exact congrArg (rowJoin (rows env (partition (flatten r)).1)) eq.symm

end Yulang.I146.C703.Masks.Fixed
