import Yulang.I144PolarDemandC695

namespace Yulang.I144.C695.StructuralTarget
open Core.PresenceGeneration (TyTerm)
open C694 (Closed eval sub)
open C694.ProductCover (evalAt)
open C694.Envelope (hull)

abbrev DemandMatch (t : Tree α p) (c : Closed) := {d : Demand t // d.denote = eval c}

def matchPolar : (c : Closed) → {p : Bool} → (t : Tree α p) → t.Pure → Option (DemandMatch t c)
  | .top,true,_,_ => some ⟨.any,rfl⟩
  | .bottom,false,_,_ => some ⟨.any,rfl⟩
  | .inter a b,true,t,hp => do
    let l ← matchPolar a t hp
    let r ← matchPolar b t hp
    return ⟨.both l.val r.val,by
      change (.inter l.val.denote r.val.denote : Common.Ty) = .inter (eval a) (eval b)
      rw [l.property,r.property]⟩
  | .union a b,false,t,hp => do
    let l ← matchPolar a t hp
    let r ← matchPolar b t hp
    return ⟨.both l.val r.val,by
      change (.union l.val.denote r.val.denote : Common.Ty) = .union (eval a) (eval b)
      rw [l.property,r.property]⟩
  | .pair a b,_,.pair t u,hp => do
    let l ← matchPolar a t hp.1
    let r ← matchPolar b u hp.2
    return ⟨.pair l.val r.val,by
      change Common.pair l.val.denote r.val.denote = Common.pair (eval a) (eval b)
      rw [l.property,r.property]⟩
  | .variant a b,_,.variant label t,hp =>
    if eq : a = label then do
      let q ← matchPolar b t hp
      return ⟨.variant label q.val,by
        change Common.variant label q.val.denote = Common.variant a (eval b)
        rw [q.property,eq]⟩
    else none
  | .arrow a ar b br,_,.arrow t u r s,hp => do
    let x ← matchPolar a t hp.1
    let y ← matchPolar b u hp.2.1
    return ⟨.arrow x.val y.val r s,by
      change Common.arrow x.val.denote r y.val.denote s =
        Common.arrow (eval a) (ar.eval Common.model Empty.elim) (eval b) (br.eval Common.model Empty.elim)
      rw [x.property,y.property,hp.2.2.1,hp.2.2.2,written_row_empty,written_row_empty]⟩
  | c,_,.leaf _,_ => some ⟨.leaf (eval c),rfl⟩
  | _,_,_,_ => none
termination_by structural c _ _ _ => c

theorem demand_two_worlds (t : TyTerm (Empty ⊕ Fin n)) (c : Compiled t true)
    (d : Demand c.tree) :
    (Common.Subtype (evalAt t topLocal) d.denote ∧
      Common.Subtype (evalAt t bottomLocal) d.denote) ↔
      ∀ l, Common.Subtype (evalAt t l) d.denote := by
  constructor
  · intro bounds l
    have every : ∀ v ∈ c.tree.samples, Common.Subtype (c.tree.read v) d.denote := by
      intro v hit
      rw [c.meaning]
      rcases c.endpoints v hit with rfl | rfl
      · exact bounds.1
      · exact bounds.2
    exact c.meaning l ▸ d.exact_samples.mp every l
  · intro all
    exact ⟨all topLocal,all bottomLocal⟩

def polarShortcut (t : TyTerm (Empty ⊕ Fin n)) (c : Closed) : Option (Shortcut t c) := do
  let got ← compile t true
  let d ← matchPolar c got.tree got.pure
  return ⟨(by
    rw [← got.envelope,← d.property]
    exact d.val.exact_envelope.trans
      ⟨fun h l => got.meaning l ▸ h l,fun h l => (got.meaning l).symm ▸ h l⟩),
    (by rw [← d.property]; exact demand_two_worlds t got d.val)⟩

theorem polar_matches_iff_obligation {d : C693.GenericFamily.Decl n} {a : Yulang.I141.C675.Resolved s}
    (read : Shadow.Readout d a) (target : Closed) (row : Common.Row)
    {sh : Shortcut read.type target} (_proof : polarShortcut read.type target = some sh) :
    Shadow.obligation d read (eval target,row) ↔
      Common.Subtype (eval (hull true read.type)) (eval target) :=
  matched_shadow read target sh row

end Yulang.I144.C695.StructuralTarget
