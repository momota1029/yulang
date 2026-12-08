import Yulang.I144GenericFamilyC693

namespace Yulang.I144.C693.GenericFamily
open Yulang.I144.C692
open C690.FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Typing Expr Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)
variable {table : List (Decl n)} {Γ : Decoder n s E}

def lit (Γ : Decoder n s E) (b : Inference.Base) : Packet table E Γ (.lit b) :=
  ⟨Unit,fun _ _ _ => True,fun _ _ _ => pure (.base b),fun _ _ _ =>
    (Typing.lit_iff _ _ _ _).trans ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩⟩

def pair 
    (l : Packet table E Γ a) (r : Packet table E Γ b) : Packet table E Γ (.pair a b) :=
  ⟨l.Param × r.Param,fun v e p => l.check v e p.1 ∧ r.check v e p.2,
   fun v e p => C690.FamilySemantics.productComp (l.read v e p.1) (r.read v e p.2),
   by
     intro v e out
     constructor
     · intro typed
       obtain ⟨a,b,lt,rt,wide⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
       obtain ⟨x,hx,bx⟩ := (l.exact v e a).mp lt
       obtain ⟨y,hy,by'⟩ := (r.exact v e b).mp rt
       refine ⟨(x,y),⟨hx,hy⟩,le_trans _ _ _ ?_ wide⟩
       exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨bx.1,by'.1⟩,
         fun k h => h.elim (fun e => .inl (bx.2 k e)) (fun e => .inr (by'.2 k e))⟩
     · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,above⟩
       exact .pair ((l.exact v e _).mpr ⟨x,hx,comp_refl _⟩)
         ((r.exact v e _).mpr ⟨y,hy,comp_refl _⟩) above⟩

def app 
    (fn : Packet table E Γ f) (arg : Packet table E Γ a) : Packet table E Γ (.app f a) :=
  ⟨PolyWitness.AppParameters fn.Param arg.Param,
   fun v e w => (fn.check v e w.function ∧ arg.check v e w.argument) ∧
      Comp.le Common.model (fn.read v e w.function) (Comp.arrow Common.model w.domain w.result,w.immediate) ∧
      Comp.le Common.model (arg.read v e w.argument) w.domain,
   fun _ _ w => (w.result.1,Common.rowJoin w.immediate w.result.2),
   by
     intro v e out
     constructor
     · intro typed
       obtain ⟨input,result,row,ft,xt,outBound⟩ := (Typing.app_iff _ _ _ _ _).mp typed
       obtain ⟨w,fw,fe⟩ := (fn.exact v e _).mp ft
       obtain ⟨p,pw,pe⟩ := (arg.exact v e _).mp xt
       exact ⟨⟨w,p,input,result,row⟩,⟨⟨fw,pw⟩,fe,pe⟩,outBound⟩
     · rintro ⟨p,⟨⟨fOk,xOk⟩,fcast,xcast⟩,wider⟩
       exact .app ((fn.exact v e _).mpr ⟨p.function,fOk,fcast⟩)
         ((arg.exact v e _).mpr ⟨p.argument,xOk,xcast⟩) wider⟩

def emptyRecord (Γ : Decoder n s E) : Packet table E Γ .emptyRecord :=
  ⟨Unit,fun _ _ _ => True,fun _ _ _ => pure Common.model.exactEmpty,fun _ _ _ =>
    (Typing.emptyRecord_iff _ _ _).trans ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩⟩

def record (tag : Nat) (p : Packet table E Γ a) (q : Packet table E Γ b) :
    Packet table E Γ (.record tag a b) :=
  ⟨p.Param × q.Param,
   fun v e w => (p.check v e w.1 ∧ q.check v e w.2) ∧
     Common.Subtype (q.read v e w.2).1 Common.emptyRecord,
   fun v e w =>
     let x := p.read v e w.1
     let y := q.read v e w.2
     (Common.model.record tag x.1 y.1,Common.rowJoin x.2 y.2),
   by
     intro v e out
     constructor
     · intro h
       obtain ⟨x,y,hx,hy,width,wide⟩ := (Typing.record_iff _ _ _ _ _ _).mp h
       obtain ⟨a,valid,xs⟩ := (p.exact v e x).mp hx
       obtain ⟨b,ready,ys⟩ := (q.exact v e y).mp hy
       refine ⟨(a,b),⟨⟨valid,ready⟩,Common.subtype_trans ys.1 width⟩,le_trans _ _ _ ?_ wide⟩
       exact ⟨Common.common_record_mono tag xs.1 ys.1,fun k ev => ev.elim
         (fun h => .inl (xs.2 k h)) (fun h => .inr (ys.2 k h))⟩
     · rintro ⟨⟨a,b⟩,⟨⟨goodA,goodB⟩,width⟩,above⟩
       exact .record ((p.exact v e _).mpr ⟨a,goodA,comp_refl _⟩)
         ((q.exact v e _).mpr ⟨b,goodB,comp_refl _⟩) width above⟩

structure PairChoice (P : Type) where
  inner : P
  left : Common.Ty
  right : Common.Ty
  row : Common.Row

def fst (p : Packet table E Γ a) : Packet table E Γ (.fst a) :=
  ⟨PairChoice p.Param,
   fun v e w => p.check v e w.inner ∧ Comp.le Common.model (p.read v e w.inner)
     (Common.model.pair w.left w.right,w.row),
   fun _ _ w => (w.left,w.row),
   by
     intro v e out
     constructor
     · intro h
       obtain ⟨x,y,row,t,up⟩ := (Typing.fst_iff _ _ _ _).mp h
       obtain ⟨w,ok,dist⟩ := (p.exact v e _).mp t
       exact ⟨⟨w,x,y,row⟩,⟨ok,dist⟩,up⟩
     · rintro ⟨w,⟨ok,cast⟩,up⟩
       exact .fst ((p.exact v e _).mpr ⟨w.inner,ok,cast⟩) up⟩

def snd (p : Packet table E Γ a) : Packet table E Γ (.snd a) :=
  ⟨PairChoice p.Param,
   fun v e w => p.check v e w.inner ∧ Comp.le Common.model (p.read v e w.inner)
     (Common.model.pair w.left w.right,w.row),
   fun _ _ w => (w.right,w.row),
   by
     intro v e out
     constructor
     · intro h
       obtain ⟨x,y,row,t,up⟩ := (Typing.snd_iff _ _ _ _).mp h
       obtain ⟨w,ok,dist⟩ := (p.exact v e _).mp t
       exact ⟨⟨w,x,y,row⟩,⟨ok,dist⟩,up⟩
     · rintro ⟨w,⟨ok,cast⟩,up⟩
       exact .snd ((p.exact v e _).mpr ⟨w.inner,ok,cast⟩) up⟩

def field (tag : Nat) (p : Packet table E Γ a) :
    Packet table E Γ (.field tag a) :=
  ⟨p.Param × Common.Ty × Common.Row,
   fun v e w => p.check v e w.1 ∧ Comp.le Common.model (p.read v e w.1)
     (Common.model.required tag w.2.1,w.2.2),
   fun _ _ w => w.2,
   by
     intro v e out
     constructor
     · intro h
       obtain ⟨t,row,h,wider⟩ := (Typing.field_iff _ _ _ _ _).mp h
       obtain ⟨p,ready,below⟩ := (p.exact v e _).mp h
       exact ⟨(p,t,row),⟨ready,below⟩,wider⟩
     · rintro ⟨w,⟨ok,cast⟩,up⟩
       exact .field ((p.exact v e _).mpr ⟨w.1,ok,cast⟩) up⟩

def variant  (tag : Nat) (p : Packet table E Γ a) :
    Packet table E Γ (.variant tag a) :=
  ⟨p.Param,p.check,fun v e w => (Common.model.variant tag (p.read v e w).1,(p.read v e w).2),
   by
    intro v e out
    constructor
    · intro h
      obtain ⟨x,typed,wide⟩ := (Typing.variant_iff _ _ _ _ _).mp h
      obtain ⟨w,h,le⟩ := (p.exact v e x).mp typed
      exact ⟨w,h,le_trans _ (Common.model.variant tag x.1,x.2) _ ⟨(Common.common_variant_iff tag _ _).mpr le.1,le.2⟩ wide⟩
    · rintro ⟨w,h,above⟩
      exact .variant ((p.exact v e _).mpr ⟨w,h,comp_refl _⟩) above⟩

def branch 
    (g : Packet table E Γ a) (l : Packet table E Γ b) (r : Packet table E Γ c) :
    Packet table E Γ (.branch a b c) :=
  ⟨g.Param × l.Param × r.Param,
   fun v e w => (g.check v e w.1 ∧ Common.Subtype (g.read v e w.1).1 (.base .bool)) ∧
     l.check v e w.2.1 ∧ r.check v e w.2.2,
   fun v e w =>
     let x := g.read v e w.1
     let y := l.read v e w.2.1
     let z := r.read v e w.2.2
     (Common.model.union y.1 z.1,Common.rowJoin x.2 (Common.rowJoin y.2 z.2)),
   by
     intro v e out
     constructor
     · intro t
       obtain ⟨_,x,y,c,lT,rT,wide⟩ := (Typing.branch_iff _ _ _ _ _ _).mp t
       obtain ⟨u,hu,lu⟩ := (g.exact v e _).mp c
       obtain ⟨v₁,hv,lv⟩ := (l.exact v e x).mp lT
       obtain ⟨w,hw,lw⟩ := (r.exact v e y).mp rT
       refine ⟨(u,v₁,w),⟨⟨hu,lu.1⟩,hv,hw⟩,le_trans _ _ _ ?_ wide⟩
       exact ⟨Common.common_union_mono lv.1 lw.1,fun k h => h.elim
         (fun p => .inl (lu.2 k p)) (fun p => .inr (p.elim (fun x => .inl (lv.2 k x)) (fun y => .inr (lw.2 k y))))⟩
     · rintro ⟨⟨u,v₁,w⟩,⟨⟨hu,kind⟩,hv,hw⟩,above⟩
       exact .branch ((g.exact v e (.base .bool,(g.read v e u).2)).mpr ⟨u,hu,kind,Common.rowLe_refl _⟩)
         ((l.exact v e _).mpr ⟨v₁,hv,comp_refl _⟩) ((r.exact v e _).mpr ⟨w,hw,comp_refl _⟩) above⟩

end Yulang.I144.C693.GenericFamily
