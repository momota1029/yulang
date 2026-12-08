import Yulang.I144ClosedWitnessShapeC695

namespace Yulang.I144.C695.Concrete
open C694 (Closed eval ReifiedArm)
open C694.ProductCover (Tree Locals evalAt Quoted OutputView)
open C693.GenericFamily
open Core.PresenceGeneration (TyTerm)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation localEnv)
open C690.HandlerComposition (operation)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I141.C675 (Resolved)

def evaluate (a : Fin m → Closed) : Locals m := fun j => eval (a j)

def spell (flags : Fin m → Bool) : Fin m → Closed :=
  fun j => if flags j then .top else .bottom

theorem spell_exact (flags : Fin m → Bool) : evaluate (spell flags) = extreme flags := by
  funext j
  unfold evaluate spell extreme
  split <;> rfl

structure QuotedSamples (t : TyTerm (Empty ⊕ Fin m)) where
  representatives : List (Fin m → Closed)
  nonempty : representatives ≠ []
  sufficiently_many : ∀ out,
    (∀ a ∈ representatives, Common.Subtype (evalAt t (evaluate a)) out) ↔
      ∀ l, Common.Subtype (evalAt t l) out

structure QuoteTree (t : TyTerm (Empty ⊕ Fin m)) where
  typed : Quoted t
  codes : List (Fin m → Closed)
  readback : codes.map evaluate = typed.tree.samples

def quoteLeaf (t : TyTerm (Empty ⊕ Fin m)) : Option (QuoteTree t) :=
  let high := C694.ProductCover.high t
  if ok : tests (extendFlags high) true t = true then
    let sup := extreme high
    let encoded : Quoted t :=
      ⟨.leaf (evalAt t) sup (fun l =>
        from_variance t (extendFlags high) (localEnv Empty.elim l) (localEnv Empty.elim sup)
          (extremal_types high l) (locals_rows_equal _ _) true ok),fun _ => rfl⟩
    some ⟨encoded,[spell high],by simp [encoded,Tree.samples,sup,spell_exact]⟩
  else none

def quoteTree (t : TyTerm (Empty ⊕ Fin m)) : Option (QuoteTree t) :=
  match t with
  | .pair a b => do
    let x ← quoteTree a
    let y ← quoteTree b
    let z : Quoted (.pair a b) := ⟨.pair x.typed.tree y.typed.tree,fun l => by
      change Common.pair (x.typed.tree.read l) (y.typed.tree.read l) = Common.pair (evalAt a l) (evalAt b l)
      rw [x.typed.meaning l,y.typed.meaning l]⟩
    return ⟨z,x.codes ++ y.codes,by simp [z,Tree.samples,x.readback,y.readback]⟩
  | t => quoteLeaf t

def QuoteTree.samples {t : TyTerm (Empty ⊕ Fin m)} (q : QuoteTree t) : QuotedSamples t :=
  ⟨q.codes,by
     intro h
     have e : q.typed.tree.samples = [] := q.readback.symm.trans (by rw [h]; rfl)
     exact q.typed.tree.samples_nonempty e,
   fun out => by
     constructor
     · intro bounds
       apply (C694.ProductCover.quoted_cover t q.typed out).mp
       intro l mem
       rw [← q.readback] at mem
       obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
       exact bounds x hit
     · exact fun all a _ => all (evaluate a)⟩

def quoteArrow (t : TyTerm (Empty ⊕ Fin m)) : Option (QuotedSamples t) :=
  match t with
  | .arrow a ir b orow =>
    let af := C694.ArrowCover.flags a false
    let bf := C694.ArrowCover.flags b true
    if lo : tests (extendFlags af) false a = true then
      if hi : tests (extendFlags bf) true b = true then
        some ⟨[spell bf,spell af],by simp,fun target => by
          constructor
          · intro all l
            let targetP := fun x : Common.Ty => Common.Subtype x target
            have hb := all (spell bf) (by simp)
            have ha := all (spell af) (by simp)
            have highArm := Eq.mp (congrArg targetP (C694.ArrowCover.eval_arrow a b ir orow (evaluate (spell bf)))) hb
            have lowArm := Eq.mp (congrArg targetP (C694.ArrowCover.eval_arrow a b ir orow (evaluate (spell af)))) ha
            have low : ∀ x, Common.Subtype (evalAt a (evaluate (spell af))) (evalAt a x) := by
              intro x
              rw [spell_exact]
              exact C694.ArrowCover.bound a false lo x
            have high : ∀ x, Common.Subtype (evalAt b x) (evalAt b (evaluate (spell bf))) := by
              intro x
              rw [spell_exact]
              exact C694.ArrowCover.bound b true hi x
            have all := (C694.ArrowCover.arrow_extrema (evalAt a) (evalAt b) _ _ low high _ _ _).mpr
              ⟨highArm,lowArm⟩ l
            exact Eq.mpr (congrArg targetP (C694.ArrowCover.eval_arrow a b ir orow l)) all
          · exact fun all a _ => all (evaluate a)⟩
      else none
    else none
  | _ => none

structure Reified (ds : List (Decl 0)) (r : Decl 0) (arm : Resolved s) where
  samples : List (Fin r.locals → Closed)
  nonempty : samples ≠ []
  models : ∀ Γ action out,
    (∀ a ∈ samples, Typing (semantics ds Fin.elim0)
      (operation Γ (r.interpret Fin.elim0) (evaluate a) action) arm.embed out) ↔
    ∀ l, Typing (semantics ds Fin.elim0) (operation Γ (r.interpret Fin.elim0) l action) arm.embed out

def one {ds : List (Decl 0)} {r : Decl 0} {arm : Resolved s}
    (a : ReifiedArm ds r arm) : Reified ds r arm :=
  ⟨[a.values],by simp,fun Γ input out =>
    ⟨fun all l => a.lift Γ input l out (all _ (by simp)),fun all code _ => all (evaluate code)⟩⟩

def fromObserved {ds : List (Decl 0)} {r : Decl 0} {arm : Resolved s}
    {t u : TyTerm (Empty ⊕ Fin r.locals)}
    (raw : r.arg = .authored t) (q : OutputView t s arm u) (cert : QuotedSamples u) :
    Reified ds r arm :=
  ⟨cert.representatives,cert.nonempty,fun Γ act out => by
    have least (l : Locals r.locals) :
        C694.ProjectionPath.Least (semantics ds Fin.elim0) (operation Γ (r.interpret Fin.elim0) l act)
          arm.embed (pure (evalAt u l)) :=
      q.meaning _ _ l (by simp [operation,Decl.interpret,raw,Centre.eval,evalAt])
    constructor
    · intro given l
      apply (least l out).mpr
      exact ⟨(cert.sufficiently_many out.1).mp
        (fun a hit => ((least (evaluate a) out).mp (given a hit)).1) l,Common.rowEmpty_le _⟩
    · exact fun all a _ => all (evaluate a)⟩

def structural {ds : List (Decl 0)} (r : Decl 0) (arm : Resolved s) : Option (Reified ds r arm) :=
  match proof : r.arg with
  | .authored t => do
    let v ← C694.ProductCover.read t arm
    let q ← ((quoteTree v.1).map QuoteTree.samples).orElse fun _ => quoteArrow v.1
    return fromObserved proof v.2 q
  | _ => none

def choose {ds : List (Decl 0)} (r : Decl 0) (arm : Resolved s) : Option (Reified ds r arm) :=
  ((C694.ArmProbe.localPolicy r arm).map one).orElse fun _ => structural r arm

end Yulang.I144.C695.Concrete
