import Yulang.I144ProjectionPathsC694

namespace Yulang.I144.C694.Projected
open ProjectionPath
open C693.GenericFamily
open Core.PresenceGeneration (TyTerm)
open Yulang.I141.C675 (Resolved)

inductive Readout (r : Decl n) (t : TyTerm (Empty ⊕ Fin r.locals)) (s : Nat) :
    Resolved s → Type where
  | path {e : Resolved s} {a : TyTerm (Empty ⊕ Fin r.locals)} (root : Rooted 0 e)
      (walk : Walk root.val t a) : Readout r t s e
  | relay {f a : Resolved s} (linked : C693.RelayScope.relay 0 f a = true)
      (sound : structurallyIncluded r.arg r.result = true) : Readout r t s (.app f a)
  | outer (j : Nat) (far : 2 ≤ j) : Readout r t s (.var j)
  | lit (b : Inference.Base) : Readout r t s (.lit b)
  | empty : Readout r t s .emptyRecord
  | pair : Readout r t s a → Readout r t s b → Readout r t s (.pair a b)
  | record (label : Nat) : Readout r t s a → Readout r t s b → Readout r t s (.record label a b)
  | variant (label : Nat) : Readout r t s a → Readout r t s (.variant label a)
  | branch : Readout r t s a → Readout r t s b → Readout r t s c → Readout r t s (.branch a b c)

def fromPath (r : Decl n) (t : TyTerm (Empty ⊕ Fin r.locals)) (e : Resolved s) :
    Option (Readout r t s e) := do
  let root ← see 0 e
  let choice ← get root.val t
  return .path root choice.2

def searchView (r : Decl n) (t : TyTerm (Empty ⊕ Fin r.locals)) :
    (e : Resolved s) → Option (Readout r t s e)
  | .var j => if yes : 2 ≤ j then some (.outer j yes) else fromPath r t (.var j)
  | .fst a => fromPath r t (.fst a)
  | .snd a => fromPath r t (.snd a)
  | .lit b => some (.lit b)
  | .emptyRecord => some .empty
  | .app f a =>
    if pair : C693.RelayScope.relay 0 f a = true then
      if consistent : structurallyIncluded r.arg r.result = true then
        some (.relay pair consistent)
      else none
    else none
  | .pair a b => do return .pair (← searchView r t a) (← searchView r t b)
  | .record k a b => do return .record k (← searchView r t a) (← searchView r t b)
  | .variant k a => (searchView r t a).map (.variant k)
  | .branch g a b => do return .branch (← searchView r t g) (← searchView r t a) (← searchView r t b)
  | _ => none
termination_by structural e => e

def demands {r : Decl n} {t : TyTerm (Empty ⊕ Fin r.locals)}
    (view : Readout r t s e) : List (TyTerm (Empty ⊕ Fin r.locals)) :=
  match view with
  | .path (a := a) _ _ => [a]
  | .relay _ _ | .outer _ _ | .lit _ | .empty => []
  | .pair a b | .record _ a b => demands a ++ demands b
  | .variant _ a => demands a
  | .branch g a b => (demands g ++ demands a) ++ demands b

def flags {r : Decl n} {t : TyTerm (Empty ⊕ Fin r.locals)}
    (view : Readout r t s e) (j : Fin r.locals) : Bool :=
  (demands view).any (wantsHigh (Sum.elim Empty.elim (fun i => decide (i = j))) true)

def checked {r : Decl n} {t : TyTerm (Empty ⊕ Fin r.locals)} (view : Readout r t s e) : Bool :=
  (demands view).all (tests (extendFlags (flags view)) true)

end Yulang.I144.C694.Projected
