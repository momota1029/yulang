import Yulang.I144GenericDataC693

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

def lambda (p : Packet table (Computation × E) (monoΓ Γ) b) :
    Packet table E Γ (.lam b) :=
  ⟨Computation × p.Param,fun v e w => p.check v (w.1,e) w.2,
   fun v e w => pure (Comp.arrow Common.model w.1 (p.read v (w.1,e) w.2)),
   by
     intro v e out
     rw [Typing.lam_iff]
     constructor
     · rintro ⟨a,z,typed,wide⟩
       obtain ⟨w,h,sub⟩ := (p.exact v (a,e) z).mp typed
       refine ⟨⟨a,w⟩,h,le_trans _ _ _ ⟨?_,Common.rowEmpty_le _⟩ wide⟩
       exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
         ⟨Common.subtype_refl _,Common.rowLe_refl _,sub.1,sub.2⟩
     · rintro ⟨⟨a,w⟩,ready,above⟩
       exact ⟨a,_,(p.exact v (a,e) _).mpr ⟨w,ready,comp_refl _⟩,above⟩⟩

def polyΓ (Γ : Decoder n s E) (a : Expr s) : Decoder n s E :=
  fun v e => .poly a (Γ v e) :: Γ v e

def pushSaved (env : List (Slot table s E)) {a : Resolved s}
    (p : Packet table E (decode env) a.embed) : List (Slot table s E) :=
  .poly ⟨decode env,a,p⟩ :: env

theorem pushSaved_eq (env : List (Slot table s E)) {a : Resolved s}
    (p : Packet table E (decode env) a.embed) : decode (pushSaved env p) = polyΓ (decode env) a.embed := rfl

def BoundParam (p : Packet table E Γ a) (q : Packet table (Computation × E) (monoΓ Γ) b) :=
  p.Param × q.Param

def computedCheck (p : Packet table E Γ a) (q : Packet table (Computation × E) (monoΓ Γ) b)
    (v : Fin n → Common.Ty) (e : E) (w : BoundParam p q) : Prop :=
  p.check v e w.1 ∧ q.check v (pure (p.read v e w.1).1,e) w.2

def computedRead (p : Packet table E Γ a) (q : Packet table (Computation × E) (monoΓ Γ) b)
    (v : Fin n → Common.Ty) (e : E) (w : BoundParam p q) : Computation :=
  let r := p.read v e w.1
  let t := q.read v (pure r.1,e) w.2
  (t.1,Common.rowJoin r.2 t.2)

theorem computed_model (p : Packet table E Γ a) (q : Packet table (Computation × E) (monoΓ Γ) b)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    (∃ input result,
      Typing (semantics table v) (Γ v e) a input ∧
      Typing (semantics table v) (.mono (pure input.1) :: Γ v e) b result ∧
      Comp.le Common.model (result.1,Common.rowJoin input.2 result.2) out) ↔
    ∃ w, computedCheck p q v e w ∧ Comp.le Common.model (computedRead p q v e w) out := by
  constructor
  · rintro ⟨oldA,oldB,first,second,wider⟩
    obtain ⟨pA,okA,lower⟩ := (p.exact v e oldA).mp first
    let a' := p.read v e pA
    have newer : Typing _ (.mono (pure a'.1) :: Γ v e) b oldB :=
      C690.CaptureTransport.typing_refines second
        (.cons (.mono ⟨lower.1,Common.rowEmpty_le _⟩) (C690.CaptureTransport.Env.same _))
    obtain ⟨pB,okB,down⟩ := (q.exact v (pure a'.1,e) oldB).mp newer
    refine ⟨(pA,pB),⟨okA,okB⟩,le_trans _ _ _ ?_ wider⟩
    exact ⟨down.1,fun i h => h.elim (fun yes => Or.inl (lower.2 i yes)) (fun yes => Or.inr (down.2 i yes))⟩
  · rintro ⟨⟨pA,pB⟩,⟨okA,okB⟩,above⟩
    let a' := p.read v e pA
    let b' := q.read v (pure a'.1,e) pB
    exact ⟨a',b',(p.exact v e _).mpr ⟨pA,okA,comp_refl _⟩,(q.exact v _ _).mpr ⟨pB,okB,comp_refl _⟩,above⟩

def computedLet (p : Packet table E Γ a) (q : Packet table (Computation × E) (monoΓ Γ) b)
    (no : a.isValue = false) : Packet table E Γ (.letE a b) :=
  ⟨BoundParam p q,computedCheck p q,computedRead p q,fun v e out =>
    (Typing.letComputed_iff _ _ _ _ _ no).trans (computed_model p q v e out)⟩

def PureParam (p : Packet table E Γ a) (q : Packet table E (polyΓ Γ a) b) :=
  p.Param × q.Param

def polyCheck (p : Packet table E Γ a) (q : Packet table E (polyΓ Γ a) b)
    (v : Fin n → Common.Ty) (e : E) (w : PureParam p q) : Prop :=
  (p.check v e w.1 ∧ Common.rowLe (p.read v e w.1).2 Common.rowEmpty) ∧ q.check v e w.2

theorem poly_model (p : Packet table E Γ a) (q : Packet table E (polyΓ Γ a) b)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    ((∃ value, Typing (semantics table v) (Γ v e) a (pure value)) ∧
      Typing (semantics table v) (.poly a (Γ v e) :: Γ v e) b out) ↔
    ∃ w, polyCheck p q v e w ∧ Comp.le Common.model (q.read v e w.2) out := by
  constructor
  · rintro ⟨⟨value,typed⟩,continued⟩
    obtain ⟨u,ready,pureEnough⟩ := (p.exact v e (pure value)).mp typed
    obtain ⟨w,fits,below⟩ := (q.exact v e out).mp continued
    exact ⟨(u,w),⟨⟨ready,pureEnough.2⟩,fits⟩,below⟩
  · rintro ⟨⟨u,w⟩,⟨⟨ready,pureEnough⟩,fits⟩,below⟩
    exact ⟨⟨(p.read v e u).1,(p.exact v e _).mpr ⟨u,ready,Common.subtype_refl _,pureEnough⟩⟩,
      (q.exact v e out).mpr ⟨w,fits,below⟩⟩

def generalLet (p : Packet table E Γ a) (pol : Packet table E (polyΓ Γ a) b)
    (mon : Packet table (Computation × E) (monoΓ Γ) b) (value : a.isValue = true) :
    Packet table E Γ (.letE a b) :=
  ⟨PureParam p pol ⊕ BoundParam p mon,
   fun v e => Sum.elim (polyCheck p pol v e) (computedCheck p mon v e),
   fun v e => Sum.elim (fun w => pol.read v e w.2) (computedRead p mon v e),
   by
     intro v e out
     apply (Typing.letValue_iff _ _ _ _ _ value).trans
     apply (or_congr (poly_model p pol v e out) (computed_model p mon v e out)).trans
     constructor
     · rintro (⟨w,h,le⟩ | ⟨w,h,le⟩)
       · exact ⟨.inl w,h,le⟩
       · exact ⟨.inr w,h,le⟩
     · rintro ⟨(w | w),h,le⟩
       · exact .inl ⟨w,h,le⟩
       · exact .inr ⟨w,h,le⟩⟩

def lambdaLet (p : Packet table E Γ (.lam a)) (q : Packet table E (polyΓ Γ (.lam a)) b) :
    Packet table E Γ (.letE (.lam a) b) :=
  ⟨PureParam p q,polyCheck p q,fun v e w => q.read v e w.2,
   fun v e out =>
     (C691.ValueLet.pureable_value_has_only_one_semantic_branch _ _ _ _ rfl
       (C690.LetComposition.lambda_purifies _ _ _) out).trans (poly_model p q v e out)⟩

end Yulang.I144.C693.GenericFamily
