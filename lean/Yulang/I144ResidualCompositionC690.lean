import Yulang.I144LiveEvidenceC690

/-! Symbolic constructor algebra that preserves yet-unsolved
application obligations. A pre-valuation plan is an exact residual,
not a guaranteed successful type result. -/
namespace Yulang.I144.C690.ResidualComposition
open Common (Ty rowEmpty)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open FamilySemantics (Typed productComp unionComp le_trans)

inductive IR (n : Nat) where
  | ready : FamilyComposition.Code n → IR n
  | pair : IR n → IR n → IR n
  | variant : Nat → IR n → IR n
  | branch : IR n → IR n → IR n
  | call : OuterSymbolic.Signature n → IR n → IR n

def IR.read (v : Fin n → Ty) : IR n → Computation
  | .ready p => p.read v
  | .pair a b => productComp (a.read v) (b.read v)
  | .variant tag a => (Common.variant tag (a.read v).1,(a.read v).2)
  | .branch a b => unionComp (a.read v) (b.read v)
  | .call callee _ =>
    let x := callee.interpret v
    ApplicationComposition.result (x.result,Yulang.I143.C680.FreeAxisFamily.row x.effect.declaration) rowEmpty

def IR.holds (v : Fin n → Ty) : IR n → Prop
  | .ready _ => True
  | .pair a b | .branch a b => a.holds v ∧ b.holds v
  | .variant _ a => a.holds v
  | .call callee a =>
    a.holds v ∧ Comp.le Common.model (a.read v) (pure (callee.interpret v).accepts)

structure Packet (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) where
  ir : IR n
  exact : ∀ v out, Typed table t v out ↔ ir.holds v ∧ Comp.le Common.model (ir.read v) out

def ready (p : FamilyComposition.Certified table t) : Packet table t :=
  ⟨.ready p.code,fun v out => (p.proof v out).trans ⟨fun h => ⟨trivial,h⟩,And.right⟩⟩

variable {table : List (SymbolicCenter.Ref n)} {a b : Resolved 1}

def pair (p : Packet table a) (q : Packet table b) : Packet table (.pair a b) :=
  ⟨.pair p.ir q.ir,by
    intro v out
    constructor
    · intro typed
      change Typing (SymbolicTyping.semantics table v) [] (.pair a.embed b.embed) out at typed
      cases typed with
      | pair left right final =>
        obtain ⟨pa,al⟩ := (p.exact v _).mp left
        obtain ⟨qb,br⟩ := (q.exact v _).mp right
        refine ⟨⟨pa,qb⟩,le_trans _ _ _ ?_ final⟩
        exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨al.1,br.1⟩,
          fun k r => r.elim (fun h => .inl (al.2 k h)) (fun h => .inr (br.2 k h))⟩
    · rintro ⟨⟨x,y⟩,above⟩
      exact .pair ((p.exact v _).mpr ⟨x,comp_refl _⟩) ((q.exact v _).mpr ⟨y,comp_refl _⟩) above⟩

def variant (label : Nat) (p : Packet table a) : Packet table (.variant label a) :=
  ⟨.variant label p.ir,by
    intro v out
    constructor
    · intro typed
      change Typing (SymbolicTyping.semantics table v) [] (.variant label a.embed) out at typed
      cases typed with
      | variant some final =>
        obtain ⟨h,sub⟩ := (p.exact v _).mp some
        refine ⟨h,le_trans _ _ _ ?_ final⟩
        exact ⟨(Common.common_variant_iff _ _ _).mpr sub.1,sub.2⟩
    · rintro ⟨h,above⟩
      exact .variant ((p.exact v _).mpr ⟨h,comp_refl _⟩) above⟩

def branch (p : Packet table a) (q : Packet table b) : Packet table (.branch (.lit .bool) a b) :=
  ⟨.branch p.ir q.ir,by
    intro v out
    constructor
    · intro typed
      change Typing (SymbolicTyping.semantics table v) [] (.branch (.lit .bool) a.embed b.embed) out at typed
      cases typed with
      | branch guard left right final =>
        obtain ⟨pa,al⟩ := (p.exact v _).mp left
        obtain ⟨qb,br⟩ := (q.exact v _).mp right
        refine ⟨⟨pa,qb⟩,le_trans _ _ _ ?_ final⟩
        exact ⟨Common.common_union_mono al.1 br.1,
          fun k r => Or.inr (r.elim (fun h => .inl (al.2 k h)) (fun h => .inr (br.2 k h)))⟩
    · rintro ⟨⟨x,y⟩,above⟩
      refine .branch (eg := rowEmpty) (.lit (comp_refl _))
        ((p.exact v _).mpr ⟨x,comp_refl _⟩) ((q.exact v _).mpr ⟨y,comp_refl _⟩) ?_
      exact ⟨above.1,fun k r => r.elim False.elim (above.2 k)⟩⟩

def call (p : FamilyComposition.Certified table a) (cap : OuterSymbolic.Signature n)
    (view : p.code = .imported cap) (q : Packet table b) : Packet table (.app a b) :=
  ⟨.call cap q.ir,by
    intro v out
    let offer := cap.interpret v
    let ret : Computation := (offer.result,Yulang.I143.C680.FreeAxisFamily.row offer.effect.declaration)
    have callee : LetComposition.Minimum (SymbolicTyping.semantics table v) [] a.embed
        (Comp.arrow Common.model (pure offer.accepts) ret,rowEmpty) := by
      intro c
      have same : p.code.read v = (Comp.arrow Common.model (pure offer.accepts) ret,rowEmpty) :=
        congrArg (fun e => e.read v) view
      apply (p.proof v c).trans
      change Comp.le Common.model (p.code.read v) c ↔ _
      exact Iff.of_eq (congrArg (fun k => Comp.le Common.model k c) same)
    constructor
    · intro typed
      change Typing (SymbolicTyping.semantics table v) [] (.app a.embed b.embed) out at typed
      obtain ⟨dom,ran,start,typedFn,typedArg,above⟩ :=
        (Typing.app_iff _ _ _ _ _).mp typed
      obtain ⟨ready,argsub⟩ := (q.exact v _).mp typedArg
      have atHandler : LetComposition.Minimum (SymbolicTyping.semantics table v) [] b.embed (q.ir.read v) :=
        fun c => (q.exact v c).trans ⟨And.right,fun h => ⟨ready,h⟩⟩
      have bounds := (ApplicationComposition.exact _ [] a.embed b.embed _
        ret _ rowEmpty callee atHandler out).mp (.app typedFn typedArg above)
      exact ⟨⟨ready,bounds.1⟩,bounds.2⟩
    · rintro ⟨⟨ready,fits⟩,above⟩
      have atHandler : LetComposition.Minimum (SymbolicTyping.semantics table v) [] b.embed (q.ir.read v) :=
        fun c => (q.exact v c).trans ⟨And.right,fun h => ⟨ready,h⟩⟩
      exact (ApplicationComposition.exact _ [] a.embed b.embed _
        ret _ rowEmpty callee atHandler out).mpr ⟨fits,above⟩⟩

def compile (table : List (SymbolicCenter.Ref n)) : (t : Resolved 1) → Option (Packet table t)
  | .pair a b => do return pair (← compile table a) (← compile table b)
  | .variant tag a => do return variant tag (← compile table a)
  | .branch (.lit .bool) a b => do return branch (← compile table a) (← compile table b)
  | .app f x => do
    let p ← FamilyComposition.compile table f
    let q ← compile table x
    match h : p.code with
    | .imported cap => some (call p cap h q)
    | _ => none
  | t => (FamilyComposition.compile table t).map ready

theorem source_models (p : Packet table a) (v : Fin n → Ty) :
    (∃ out, Typed table a v out) ↔ p.ir.holds v :=
  ⟨fun ⟨out,h⟩ => ((p.exact v out).mp h).1,fun yes => ⟨p.ir.read v,(p.exact v _).mpr ⟨yes,comp_refl _⟩⟩⟩

end Yulang.I144.C690.ResidualComposition
