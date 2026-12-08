import Yulang.I144CompileStructuralTargetC695

namespace Yulang.I144.C695.StructuralTarget
open Core.PresenceGeneration (TyTerm RowTerm)
open C694 (Closed eval SubCert sub)
open C694.ProductCover (evalAt)
open C694.Envelope (hull arrow_rows_are_empty)

abbrev FrameMatch (t : Tree α p) (c : Closed) := { m : t.Target // t.denote m = eval c }

theorem written_row_empty (r : RowTerm Empty) : r.eval Common.model Empty.elim = Common.rowEmpty :=
  arrow_rows_are_empty r Empty.elim (fun x => x.elim)

def matchFrame : (t : Tree α p) → t.Pure → (c : Closed) → Option (FrameMatch t c)
  | .leaf _, _, c => some ⟨eval c,rfl⟩
  | .pair a b, hp, .pair x y => do
    let l ← matchFrame a hp.1 x
    let r ← matchFrame b hp.2 y
    return ⟨(l.val,r.val),by
      change Common.pair (a.denote l.val) (b.denote r.val) = Common.pair (eval x) (eval y)
      rw [l.property,r.property]⟩
  | .variant tag a, hp, .variant next x =>
    if h : tag = next then do
      let l ← matchFrame a hp x
      return ⟨l.val,by
        change Common.variant tag (a.denote l.val) = Common.variant next (eval x)
        rw [l.property,h]⟩
    else none
  | .arrow a b r s, hp, .arrow x xr y yr => do
    let l ← matchFrame a hp.1 x
    let u ← matchFrame b hp.2.1 y
    return ⟨(l.val,u.val),by
      change Common.arrow (a.denote l.val) r (b.denote u.val) s =
        Common.arrow (eval x) (xr.eval Common.model Empty.elim) (eval y) (yr.eval Common.model Empty.elim)
      rw [l.property,u.property,hp.2.2.1,hp.2.2.2,written_row_empty,written_row_empty]⟩
  | _,_,_ => none

abbrev TargetsMatch (t : Tree α true) (c : Closed) := { m : Targets t // m.denote = eval c }

def matchTargets (t : Tree α true) (hp : t.Pure) : (c : Closed) → Option (TargetsMatch t c)
  | .top => some ⟨.any,rfl⟩
  | .inter a b => do
    let x ← matchTargets t hp a
    let y ← matchTargets t hp b
    return ⟨.both x.val y.val,by
      change (.inter x.val.denote y.val.denote : Common.Ty) = .inter (eval a) (eval b)
      rw [x.property,y.property]⟩
  | c => (matchFrame t hp c).map fun h => ⟨.aligned h.val,h.property⟩

structure Shortcut (t : TyTerm (Empty ⊕ Fin n)) (c : Closed) : Type where
  exactGuard : Common.Subtype (eval (hull true t)) (eval c) ↔
    ∀ l, Common.Subtype (evalAt t l) (eval c)
  endpointGuard : (Common.Subtype (evalAt t topLocal) (eval c) ∧
      Common.Subtype (evalAt t bottomLocal) (eval c)) ↔
    ∀ l, Common.Subtype (evalAt t l) (eval c)

def makeShortcut (t : TyTerm (Empty ⊕ Fin n)) (c : Closed) : Option (Shortcut t c) := do
  let got ← compile t true
  let target ← matchTargets got.tree got.pure c
  return ⟨(by
    rw [← got.envelope,← target.property]
    exact target.val.exact_envelope.trans
      ⟨fun h l => got.meaning l ▸ h l,fun h l => (got.meaning l).symm ▸ h l⟩),
    (by rw [← target.property]; exact two_worlds_exact t got target.val)⟩

def positiveGuard (t : TyTerm (Empty ⊕ Fin n)) (c : Closed) :
    Option {_stamp : Unit // ∀ l, Common.Subtype (evalAt t l) (eval c)} := do
  let sh ← makeShortcut t c
  let decision ← sub (hull true t) c
  return ⟨(),sh.exactGuard.mp decision.property⟩

theorem matched_shadow {a : Yulang.I141.C675.Resolved s} {d : C693.GenericFamily.Decl n}
    (readout : Shadow.Readout d a) (c : Closed) (w : Shortcut readout.type c) (row : Common.Row) :
    Shadow.obligation d readout (eval c,row) ↔
      Common.Subtype (eval (hull true readout.type)) (eval c) :=
  w.exactGuard.symm

end Yulang.I144.C695.StructuralTarget
