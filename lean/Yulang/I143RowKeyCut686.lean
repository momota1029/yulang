import Yulang.I143DisjointRows686

namespace Yulang.I143.C686.RowKeyCut
open Common (Row Occurrence rowLe rowJoin)
open CommonEffectRequestGeneration (RowExpr)
open CommonSignedExpressionPool (evaluate)
open CommonSignedUnionCompilation (Problem Models upperEval)
open Core.PresenceGeneration (RowTerm)
open RowJoinClosure (interpretation)

def heads : RowExpr s α → List Nat
  | .var _ | .empty => []
  | .head k => [k]
  | .union a b => heads a ++ heads b
  | .protect _ _ a | .release _ _ a | .residual _ a => heads a

def keep (allowed : Nat → Prop) (R : Row) : Row :=
  fun p => R p ∧ allowed p.1

theorem head_key (s k : Nat) (p : Occurrence) (inside : (CommonSignedRows.commonAlgebra s).head k p) :
    p.1 = k := by
  change CommonSignedRows.embedRow [Directed.raw (n := s) k] p at inside
  obtain ⟨q,mem,rfl⟩ := inside
  obtain rfl := List.mem_singleton.mp mem
  rfl

theorem lower_keep (f : RowExpr s α) (a : α → Row) (allowed : Nat → Prop)
    (heads_allowed : ∀ k ∈ heads f, allowed k) :
    f.eval (interpretation (keep allowed ∘ a)) = keep allowed (f.eval (interpretation a)) := by
  induction f with
  | var => rfl
  | empty =>
    funext p
    exact propext ⟨False.elim,And.left⟩
  | head k =>
    funext p
    apply propext
    constructor
    · intro h
      exact ⟨h,(head_key s k p h).symm ▸ heads_allowed k List.mem_cons_self⟩
    · exact And.left
  | union u v iu iv =>
    have hu : ∀ k ∈ heads u, allowed k := fun k m => heads_allowed k (List.mem_append_left _ m)
    have hv : ∀ k ∈ heads v, allowed k := fun k m => heads_allowed k (List.mem_append_right _ m)
    simp only [RowExpr.eval,iu hu,iv hv]
    funext p
    exact propext (by simp [rowJoin,keep,or_and_right])
  | protect k perm t ih =>
    simp only [RowExpr.eval,ih heads_allowed]
    rfl
  | release k perm t ih =>
    simp only [RowExpr.eval,ih heads_allowed]
    rfl
  | residual handled t ih =>
    simp only [RowExpr.eval,ih heads_allowed]
    funext p
    exact propext ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,z⟩,y⟩ => ⟨⟨x,y⟩,z⟩⟩

theorem upper_keep (f : RowTerm (Fin n)) (a : Fin n → Row) (S : Nat → Prop) :
    upperEval (keep S ∘ a) f = keep S (upperEval a f) := by
  induction f with
  | var => rfl
  | empty =>
    funext p
    exact propext ⟨False.elim,And.left⟩
  | join u v iu iv =>
    change rowJoin (upperEval (keep S ∘ a) u) (upperEval (keep S ∘ a) v) = _
    rw [iu,iv]
    funext p
    exact propext (by simp [upperEval,RowTerm.eval,Common.model,rowJoin,keep,or_and_right])

def literals (problem : Problem s n) : List Nat :=
  problem.flatMap (fun c => heads c.lower)

theorem models_keep (p : Problem s n) (a : Fin n → Row) (S : Nat → Prop)
    (scope : ∀ k ∈ literals p, S k) (model : Models p a) :
    Models p (keep S ∘ a) := by
  intro c mem
  have lower :
      evaluate (keep S ∘ a) c.lower = keep S (evaluate a c.lower) :=
    lower_keep _ _ _ (fun k hk => scope k (List.mem_flatMap.mpr ⟨c,mem,hk⟩))
  rw [lower,upper_keep]
  intro o hit
  exact ⟨model c mem o hit.1,hit.2⟩

theorem finite_key_model (p : Problem s n) (a : Fin n → Row) (model : Models p a) :
    ∃ b, Models p b ∧ (∀ i o, b i o → o.1 ∈ literals p) :=
  ⟨keep (fun k => k ∈ literals p) ∘ a,models_keep p a _ (fun _ h => h) model,fun _ _ h => h.2⟩

structure UnaryClause where
  scopes : Nat
  inputs : Nat
  problem : Problem scopes inputs
  root : Fin inputs

def UnaryClause.holds (c : UnaryClause) (R : Row) : Prop :=
  ∃ a, Models c.problem a ∧ a c.root = R

/-- Even an arbitrary disjunction of such clauses cannot force the full row:
one clause admitting the full row admits a key-cut model as well. -/
theorem no_full_guard {ι : Type} (clauses : ι → UnaryClause) :
    ¬ ∀ R, rowLe C685.ArrowShape.rowAll R ↔ ∃ i, (clauses i).holds R := by
  intro claimed
  obtain ⟨i,a,model,_⟩ := (claimed _).mp (Common.rowLe_refl C685.ArrowShape.rowAll)
  let c := clauses i
  obtain ⟨b,entire,keyed⟩ := finite_key_model c.problem a model
  have full := (claimed (b c.root)).mpr ⟨i,b,entire,rfl⟩
  let k := C681.AdaptiveTags.next (literals c.problem)
  have absent := C681.AdaptiveTags.next_fresh (literals c.problem)
  exact absent (keyed c.root (k,[]) (full (k,[]) trivial))

end Yulang.I143.C686.RowKeyCut
