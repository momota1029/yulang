import Yulang.I146ActualCallbackFullC698

/-! Internal residual IR: no user-visible difference constructor. It
interprets both formal tails and fixed/visible heads over all Common rows.
Flattening preserves row values before any decision to render or defer. -/
namespace Yulang.I146.C698.Shared.IR

open Core.PresenceGeneration (RowTerm)
open CommonEffectRequestGeneration (Computation)
open Common CommonSignedRows
open Yulang.I146.C698.Shared
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I145.C697.Emitter (join_empty_left join_empty_right)

inductive RowIR (α : Type) where
  | empty
  | atom (value : Name α)
  | join (a b : RowIR α)
  | minus (keys : List Nat) (r : RowIR α)
  deriving Repr

def RowIR.eval (arity : Nat) (ρ : α → Computation) : RowIR α → Row
  | .empty => rowEmpty
  | .atom a => (decode arity ρ a).2
  | .join a b => rowJoin (a.eval arity ρ) (b.eval arity ρ)
  | .minus ks a => commonResidual ks (a.eval arity ρ)

def fromRowTerm : RowTerm (Name α) → RowIR α
  | .empty => .empty
  | .var a => .atom a
  | .join a b => .join (fromRowTerm a) (fromRowTerm b)

theorem eval_from_row (n : Nat) (ρ : α → Computation) (r : RowTerm (Name α)) :
    (fromRowTerm r).eval n ρ = r.eval model (decode n ρ) := by
  induction r <;> simp_all [fromRowTerm,RowIR.eval,RowTerm.eval] <;> rfl

structure Piece (α : Type) where
  atom : Name α
  masked : List Nat
  deriving DecidableEq, Repr

def Fold (xs : List Row) : Row := xs.foldr rowJoin rowEmpty

theorem fold_append (a b : List Row) : Fold (a++b) = rowJoin (Fold a) (Fold b) := by
  induction a with
  | nil => exact (join_empty_left _).symm
  | cons x xs ih =>
    change rowJoin x (Fold (xs++b)) = rowJoin (rowJoin x (Fold xs)) (Fold b)
    rw [ih]
    funext p
    exact propext or_assoc.symm

theorem capture_union (a b : List Nat) (p : Occurrence) :
    Capturable (a++b) p ↔ Capturable a p ∨ Capturable b p := by
  simp only [Capturable,List.mem_append]
  exact ⟨fun ⟨h,w⟩ => h.elim (fun m => .inl ⟨m,w⟩) (fun m => .inr ⟨m,w⟩),
    fun h => h.elim (fun ⟨m,w⟩ => ⟨.inl m,w⟩) (fun ⟨m,w⟩ => ⟨.inr m,w⟩)⟩

theorem residual_append (a b : List Nat) (r : Row) :
    commonResidual (a++b) r = commonResidual a (commonResidual b r) := by
  funext p
  apply propext
  exact ⟨fun ⟨item,n⟩ => ⟨⟨item,fun h => n ((capture_union a b p).mpr (.inr h))⟩,
    fun h => n ((capture_union a b p).mpr (.inl h))⟩,
    fun ⟨⟨item,nb⟩,na⟩ => ⟨item,fun h => ((capture_union a b p).mp h).elim na nb⟩⟩

theorem residual_no_keys (r : Row) : commonResidual [] r = r := by
  funext p
  exact propext ⟨And.left,fun h => ⟨h,fun c => by cases c.1⟩⟩

theorem fold_residual (keys : List Nat) (rs : List Row) :
    commonResidual keys (Fold rs) = Fold (rs.map (commonResidual keys)) := by
  induction rs with
  | nil => exact funext fun p => propext ⟨And.left,False.elim⟩
  | cons r rs ih =>
    change commonResidual keys (rowJoin r (Fold rs)) =
      rowJoin (commonResidual keys r) (Fold (rs.map (commonResidual keys)))
    rw [residual_distributes,ih]

def Piece.eval (arity : Nat) (ρ : α → Computation) (p : Piece α) : Row :=
  commonResidual p.masked ((decode arity ρ p.atom).2)

def flatten : RowIR α → List (Piece α)
  | .empty => []
  | .atom a => [⟨a,[]⟩]
  | .join a b => flatten a ++ flatten b
  | .minus ks r => (flatten r).map (fun p => {p with masked := ks ++ p.masked})

theorem flatten_exact (arity : Nat) (ρ : α → Computation) (r : RowIR α) :
    Fold ((flatten r).map (Piece.eval arity ρ)) = r.eval arity ρ := by
  induction r with
  | empty => rfl
  | atom x =>
    let row : Row := (decode arity ρ x).2
    change rowJoin (commonResidual [] row) rowEmpty = row
    rw [residual_no_keys,join_empty_right]
  | join a b ia ib => simp only [flatten,List.map_append,fold_append,ia,ib,RowIR.eval]
  | minus ks r ih =>
    simp only [flatten,RowIR.eval,List.map_map,← ih,fold_residual]
    congr 1
    apply List.map_congr_left
    intro p _
    exact residual_append ks p.masked _

theorem own_visible_removed (k : Nat) (ks : List Nat) (hit : k ∈ ks) :
    commonResidual ks (allHandled [k]) = rowEmpty := by
  funext p
  apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨before,stay⟩
  have matched := (visible_member k p).mp before
  exact stay ⟨matched.1.symm ▸ hit,matched.2⟩

theorem other_visible_preserved (k : Nat) (ks : List Nat) (hit : k ∉ ks) :
    commonResidual ks (allHandled [k]) = allHandled [k] := by
  funext p
  apply propext
  exact ⟨And.left,fun known => ⟨known,fun gone =>
    hit (((visible_member k p).mp known).1 ▸ gone.1)⟩⟩

def Piece.read (p : Piece α) : Option (RowTerm (Name α)) :=
  match p.atom with
  | .operation k =>
    if k ∈ p.masked then some .empty else some (.var (.operation k))
  | .visible k =>
    if k ∈ p.masked then some .empty else some (.var (.visible k))
  | .param a =>
    if p.masked.isEmpty then some (.var (.param a)) else none

theorem piece_read_exact (arity : Nat) (ρ : α → Computation) (p : Piece α) (term : RowTerm (Name α))
    (read : p.read = some term) :
    term.eval model (decode arity ρ) = p.eval arity ρ := by
  cases p with
  | mk atom masked =>
    cases atom with
    | operation k =>
      by_cases h : k ∈ masked
      · simp [Piece.read,h] at read
        subst term
        change rowEmpty = commonResidual masked ((commonAlgebra arity).head k)
        funext p
        refine propext ⟨False.elim,?_⟩
        rintro ⟨raw,no⟩
        have yes := raw_head_subset arity k p raw
        have matched := (visible_member k p).mp yes
        exact no ⟨matched.1.symm ▸ h,matched.2⟩
      · simp [Piece.read,h] at read
        subst term
        change (commonAlgebra arity).head k = commonResidual masked ((commonAlgebra arity).head k)
        funext p
        refine propext ⟨?_,And.left⟩
        intro raw
        have yes := raw_head_subset arity k p raw
        exact ⟨raw,fun no => h (((visible_member k p).mp yes).1 ▸ no.1)⟩
    | visible k =>
      by_cases h : k ∈ masked
      · simp [Piece.read,h] at read
        subst term
        exact (own_visible_removed k masked h).symm
      · simp [Piece.read,h] at read
        subst term
        exact (other_visible_preserved k masked h).symm
    | param a =>
      cases masked with
      | nil =>
        simp [Piece.read] at read
        subst term
        exact (residual_no_keys _).symm
      | cons _ _ => simp [Piece.read] at read

def renderPieces : List (Piece α) → Option (RowTerm (Name α))
  | [] => some .empty
  | p::ps => do
    return .join (← p.read) (← renderPieces ps)

def render (r : RowIR α) : Option (RowTerm (Name α)) := renderPieces (flatten r)

theorem render_pieces_exact (arity : Nat) (ρ : α → Computation) (ls : List (Piece α))
    (t : RowTerm (Name α)) (got : renderPieces ls = some t) :
    t.eval model (decode arity ρ) = Fold (ls.map (Piece.eval arity ρ)) := by
  induction ls generalizing t with
  | nil =>
    cases got
    rfl
  | cons p ps ih =>
    simp only [renderPieces,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
    obtain ⟨u,one,v,rest,rfl⟩ := got
    change rowJoin (u.eval model (decode arity ρ)) (v.eval model (decode arity ρ)) = _
    rw [piece_read_exact arity ρ p u one,ih v rest]
    rfl

theorem render_exact (arity : Nat) (ρ : α → Computation) (raw : RowIR α) (term : RowTerm (Name α))
    (got : render raw = some term) : term.eval model (decode arity ρ) = raw.eval arity ρ :=
  (render_pieces_exact arity ρ _ term got).trans (flatten_exact arity ρ raw)

#guard (render (.minus [71] (.atom (.param ()) : RowIR Unit))).isNone
#guard (render (.minus [71] (.atom (.visible 71) : RowIR Unit))).isSome

end Yulang.I146.C698.Shared.IR
