import Yulang.I143LatticeDefault683

/-! Alignment is checked, not assumed. The only merged payloads in this
decoder are unions of two direct local leaves. -/
namespace Yulang.I143.C683.AlignedUnion

open Yulang.I143.C682
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open ModularEnvelope (Envelope template)
open SpinePiece (Piece)
open WidthPiece (Source Layout)

variable {n : Nat} {α : Type}

theorem collapse (a : Ty) : Common.Equivalent (.union a a) a :=
  ⟨(Common.common_union_is_join a a a).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩,
    ((Common.common_union_is_join a a (.union a a)).mp (Common.subtype_refl _)).1⟩

private theorem trans_at {r : Nat} {a b c : T}
    (ab : ProducerLeAt rowLe r a b) (bc : ProducerLeAt rowLe r b c) : ProducerLeAt rowLe r a c :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ab e o ((producerLeAt_iff_probe _ _ _).mp bc e o h))

def leafFamily (i j : Fin n) : Envelope (Fin n) where
  value e := .union (e i) (e j)
  lower := .bottom
  upper := .top
  brackets _ := ⟨CommonEffectTypeNormalisation.bottom_subtype _,CommonEffectTypeNormalisation.subtype_top _⟩
  transfer d r Q k fresh := by
    let p : Envelope (Fin n) := template (.hole i)
    let x := C679.NoFiniteProbes.tagged k
    have eq := collapse x
    exact ⟨fun h => (p.transfer d r Q k fresh).1 (trans_at h (eq.1 d r)),
      fun h => (p.transfer d r Q k fresh).2 (trans_at (eq.2 d r) h)⟩

def leafPair (i j : Fin n) : Piece n α where
  term := .union (.var (.inr i)) (.var (.inr j))
  pol k := if k then .top else .bottom
  den _ := leafFamily i j
  learned := true
  interp _ _ := rfl
  low _ := rfl
  hi _ := rfl

def joinFields (a b : Piece n α) :
    Option {r : Piece n α // r.term = .union a.term b.term} :=
  match _ha : a.term, _hb : b.term with
  | .var (.inr i), .var (.inr j) =>
    some ⟨leafPair i j,rfl⟩
  | _,_ => none

def rowValues (xs : List (Nat × Piece n α)) (e : α → Computation) (ls : Fin n → Ty) : List (Nat × Ty) :=
  xs.map (fun (l,a) => (l,(a.den e).value ls))

structure JoinResult (closed : Bool) (a b : List (Nat × Piece n α)) where
  rows : List (Nat × Piece n α)
  same : ∀ e ls,
    Common.Equivalent (.union (WidthRaw.concrete closed (rowValues a e ls))
      (WidthRaw.concrete closed (rowValues b e ls)))
      (WidthRaw.concrete closed (rowValues rows e ls))

private theorem head_correct (closed : Bool) (l : Nat) (p q r : Piece n α)
    (hp : r.term = .union p.term q.term) (xs ys : List (Nat × Piece n α))
    (tail : JoinResult closed xs ys) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent
      (.union (WidthRaw.concrete closed (rowValues ((l,p)::xs) e ls))
        (WidthRaw.concrete closed (rowValues ((l,q)::ys) e ls)))
      (WidthRaw.concrete closed (rowValues ((l,r)::tail.rows) e ls)) := by
  let a := (p.den e).value ls
  let b := (q.den e).value ls
  let c := (r.den e).value ls
  let xr := WidthRaw.concrete closed (rowValues xs e ls)
  let yr := WidthRaw.concrete closed (rowValues ys e ls)
  let zr := WidthRaw.concrete closed (rowValues tail.rows e ls)
  have eq : c = .union a b := by
    change (r.den e).value ls = .union ((p.den e).value ls) ((q.den e).value ls)
    rw [← r.interp,← p.interp,← q.interp,hp]
    rfl
  have sup := LatticeDefault.record_union l a b xr yr
  have eqTail := tail.same e ls
  change Common.Equivalent (.union (Common.record l a xr) (Common.record l b yr)) (Common.record l c zr)
  rw [eq]
  exact ⟨Common.subtype_trans sup.2 (Common.common_record_mono l (Common.subtype_refl _) eqTail.1),
    Common.subtype_trans (Common.common_record_mono l (Common.subtype_refl _) eqTail.2) sup.1⟩

def rows (closed : Bool) : (a b : List (Nat × Piece n α)) → Option (JoinResult closed a b)
  | [], [] => some ⟨[],fun _ _ => collapse _⟩
  | (l,p)::xs,(k,q)::ys =>
    if same : l = k then do
      let head ← joinFields p q
      let tail ← rows closed xs ys
      some ⟨(l,head.val)::tail.rows,by
        subst k; exact head_correct closed l p q head.val head.property xs ys tail⟩
    else none
  | _,_ => none

def merge (a b : Source n α) : Option {c : Source n α // c.code = .union a.code b.code} :=
  if same : a.normal.closed = b.normal.closed then do
    let both ← rows a.normal.closed a.normal.rows b.normal.rows
    some ⟨{
      code := .union a.code b.code
      normal := ⟨a.normal.closed,both.rows⟩
      view := fun e ls => by
        have A := a.view e ls
        have B := b.view e ls
        have shape := both.same e ls
        have transfer₁ := Common.common_union_mono A.1 B.1
        have transfer₂ := Common.common_union_mono A.2 B.2
        rw [a.normal.value,b.normal.value,← same] at transfer₁ transfer₂
        rw [Layout.value]
        change Common.Equivalent
          (Common.model.union (a.code.eval Common.model (localEnv e ls)) (b.code.eval Common.model (localEnv e ls)))
          (WidthRaw.concrete a.normal.closed (rowValues both.rows e ls))
        exact ⟨Common.subtype_trans transfer₁ shape.1,Common.subtype_trans shape.2 transfer₂⟩
      },rfl⟩
  else none

end Yulang.I143.C683.AlignedUnion
