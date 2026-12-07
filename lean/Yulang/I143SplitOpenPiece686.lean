import Yulang.I143SplitOpenEnvelope686

namespace Yulang.I143.C686.SplitOpenPiece
open Common (Ty Subtype)
open C684
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation localEnv)
open UniversalPiece (Piece)
open SplitOpenMeet (blend concrete)
open CommonFinite (producerLeAt_iff_probe)

variable {n : Nat} {α : Type}

def top : Piece n α := UniversalPiece.fromTag C683.LayeredOpen.topPiece

structure Columns (terms : Nat → TyTerm (α ⊕ Fin n)) (keys : List Nat) where
  cell : Nat → Piece n α
  exact : ∀ l ∈ keys, (cell l).term = terms l

def certify (terms : Nat → TyTerm (α ⊕ Fin n)) : (keys : List Nat) → Option (Columns terms keys)
  | [] => some ⟨fun _ => top,fun _ bad => by cases bad⟩
  | k::rest => do
    let p ← UniversalPiece.endpoint (terms k)
    let tail ← certify terms rest
    pure ⟨fun l => if l = k then p.val else tail.cell l,by
      intro l h
      by_cases eq : l = k
      · subst l
        simpa using p.property
      · simpa [eq] using tail.exact l ((List.mem_cons.mp h).resolve_left eq)⟩

structure Layout (n : Nat) (α : Type) where
  m : List Nat
  c : List Nat
  nested : ∀ l ∈ m, l ∈ c
  required : Nat → Piece n α
  optional : Nat → Piece n α
  ordered : ∀ l ∈ m, ∀ e ls, Subtype (((optional l).den e).value ls) (((required l).den e).value ls)

def Layout.env (L : Layout n α) (e : α → Computation) :=
  SplitOpenEnvelope.envelope L.m L.c L.nested (fun l => (L.required l).den e)
    (fun l => (L.optional l).den e) (fun l h => L.ordered l h e)

def Layout.pole (L : Layout n α) (b : Bool) : TyTerm α :=
  .inter (OpenPiece.flatTerm false (fun l => (L.required l).pol b) L.m)
    (.union (OpenPiece.flatTerm false (fun l => (L.optional l).pol b) L.c) .exactEmpty)

theorem Layout.low (L : Layout n α) (e : α → Computation) :
    (L.pole false).eval Common.model e = (L.env e).lower := by
  simp only [Layout.pole,TyTerm.eval,OpenPiece.flat_interp,Piece.low,Layout.env,SplitOpenEnvelope.envelope,concrete]
  rfl

theorem Layout.high (L : Layout n α) (e : α → Computation) :
    (L.pole true).eval Common.model e = (L.env e).upper := by
  simp only [Layout.pole,TyTerm.eval,OpenPiece.flat_interp,Piece.hi,Layout.env,SplitOpenEnvelope.envelope,concrete]
  rfl

structure Source (n : Nat) (α : Type) where
  code : TyTerm (α ⊕ Fin n)
  normal : Layout n α
  view : ∀ e ls, Common.Equivalent (code.eval Common.model (localEnv e ls)) ((normal.env e).value ls)

def Source.asPiece (s : Source n α) : Piece n α where
  term := s.code
  pol := s.normal.pole
  den e := UniversalEnvelope.transport (s.normal.env e) _ (s.view e)
  interp _ _ := rfl
  low := s.normal.low
  hi := s.normal.high

theorem nextRoster (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d) :
    ∀ l ∈ a ++ b, l ∈ c ++ d :=
  fun l both => (List.mem_append.mp both).elim
    (fun z => List.mem_append_left _ (sa l z)) (fun z => List.mem_append_right _ (sb l z))

theorem walk_eval (a b : List Nat) (p q : Nat → TyTerm (α ⊕ Fin n))
    (l : Nat) (e : α → Computation) (ls : Fin n → Ty) :
    (blend (.inter · ·) a b p q l).eval Common.model (localEnv e ls) =
      blend (.inter · ·) a b (fun j => (p j).eval Common.model (localEnv e ls))
        (fun j => (q j).eval Common.model (localEnv e ls)) l := by
  by_cases ha : l ∈ a <;> by_cases hb : l ∈ b <;> simp [blend,ha,hb] <;> rfl

theorem walk_obs (a b : List Nat) (p q : Nat → Ty) (l d : Nat) :
    Common.observeTy d (blend (.inter · ·) a b p q l) =
      blend (.inter · ·) a b (fun j => Common.observeTy d (p j)) (fun j => Common.observeTy d (q j)) l := by
  by_cases ha : l ∈ a <;> by_cases hb : l ∈ b <;> simp [blend,ha,hb] <;> cases d <;> rfl

theorem typed_dominance (a b c d : List Nat) (sa : ∀ l ∈ a, l ∈ c) (sb : ∀ l ∈ b, l ∈ d)
    (p q : Nat → Ty) (l : Nat) (hit : l ∈ a ++ b) :
    Subtype (blend (.inter · ·) c d p q l) (blend (.inter · ·) a b p q l) := by
  intro d' r
  rw [walk_obs,walk_obs]
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  exact SplitOpenMeet.read_dominance a b c d sa sb _ _ l r e o hit h

def meetTerm (a b : OpenPiece.Layout n α) (l r : List Nat) (k : Nat) : TyTerm (α ⊕ Fin n) :=
  blend (.inter · ·) l r (fun j => (a.cells j).term) (fun j => (b.cells j).term) k

theorem cell_view (a b : OpenPiece.Layout n α) (l r : List Nat)
    (cert : Columns (meetTerm a b l r) (l++r)) (k : Nat) (hit : k ∈ l ++ r)
    (e : α → Computation) (ls : Fin n → Ty) :
    ((cert.cell k).den e).value ls =
      blend (.inter · ·) l r (fun j => ((a.cells j).den e).value ls) (fun j => ((b.cells j).den e).value ls) k := by
  rw [← (cert.cell k).interp,cert.exact k hit,meetTerm,walk_eval]
  simp only [Piece.interp]
  rfl

def build (a b : OpenPiece.Layout n α)
    (r : Columns (meetTerm a b a.mandatory b.mandatory) (a.mandatory ++ b.mandatory))
    (o : Columns (meetTerm a b a.constrained b.constrained) (a.constrained ++ b.constrained)) : Layout n α where
  m := a.mandatory ++ b.mandatory
  c := a.constrained ++ b.constrained
  nested := nextRoster _ _ _ _ a.sub b.sub
  required := r.cell
  optional := o.cell
  ordered k m e ls := by
    rw [cell_view _ _ _ _ o k (nextRoster _ _ _ _ a.sub b.sub k m),cell_view _ _ _ _ r k m]
    exact typed_dominance _ _ _ _ a.sub b.sub _ _ k m

theorem correct (a b : OpenPiece.Layout n α)
    (r : Columns (meetTerm a b a.mandatory b.mandatory) (a.mandatory ++ b.mandatory))
    (o : Columns (meetTerm a b a.constrained b.constrained) (a.constrained ++ b.constrained))
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (.inter ((a.env e).value ls) ((b.env e).value ls))
      (((build a b r o).env e).value ls) := by
  let p := fun l => ((a.cells l).den e).value ls
  let q := fun l => ((b.cells l).den e).value ls
  change Common.Equivalent (.inter (OpenOnly.concrete p a.mandatory a.constrained)
    (OpenOnly.concrete q b.mandatory b.constrained))
    (concrete (fun l => ((r.cell l).den e).value ls) (fun l => ((o.cell l).den e).value ls)
      (a.mandatory ++ b.mandatory) (a.constrained ++ b.constrained))
  unfold concrete
  rw [C683.WidthUnionView.concrete_pointwise false _ _ _ (fun k hit => cell_view _ _ _ _ r k hit e ls),
      C683.WidthUnionView.concrete_pointwise false _ _ _ (fun k hit => cell_view _ _ _ _ o k hit e ls)]
  exact SplitOpenMeet.concrete_exact _ _ _ _ a.sub b.sub p q

def merge (a b : OpenPiece.Source n α) :
    Option {z : Source n α // z.code = .inter a.code b.code} := do
  let r ← certify (meetTerm a.normal b.normal a.normal.mandatory b.normal.mandatory)
    (a.normal.mandatory ++ b.normal.mandatory)
  let o ← certify (meetTerm a.normal b.normal a.normal.constrained b.normal.constrained)
    (a.normal.constrained ++ b.normal.constrained)
  let z : Source n α :=
    { code := .inter a.code b.code, normal := build a.normal b.normal r o
      view := fun e ls => Common.equivalent_trans
        ⟨Common.common_inter_mono (a.view e ls).1 (b.view e ls).1,
          Common.common_inter_mono (a.view e ls).2 (b.view e ls).2⟩ (correct a.normal b.normal r o e ls) }
  pure ⟨z,rfl⟩

end Yulang.I143.C686.SplitOpenPiece
