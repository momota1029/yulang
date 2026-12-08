import Yulang.I144SavedDescriptorPreviewC692
namespace Yulang.I144.C693.Structural
open Yulang.I144.C692
open Yulang.I144.C692.SavedPreview
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

variable {table : List (SymbolicCenter.Ref n)}

def variant {env : List (RuntimeSlot table E)} (tag : Nat) (p : TermPacket table env a) :
    TermPacket table env (.variant tag a) :=
  ⟨p.Params,p.valid,fun v e w => (Common.model.variant tag (p.read v e w).1,(p.read v e w).2),
   by
    intro v e out
    constructor
    · intro h
      obtain ⟨x,typed,wide⟩ := (Typing.variant_iff _ _ _ _ _).mp h
      obtain ⟨w,h,le⟩ := (p.exact v e x).mp typed
      exact ⟨w,h,le_trans _ (Common.model.variant tag x.1,x.2) _ ⟨(Common.common_variant_iff tag _ _).mpr le.1,le.2⟩ wide⟩
    · rintro ⟨w,h,above⟩
      exact .variant ((p.exact v e _).mpr ⟨w,h,comp_refl _⟩) above⟩

def computed {env : List (RuntimeSlot table E)} {a b : Resolved 1}
    (rhs : TermPacket table env a.embed) (body : TermPacket table (pushMono env) b.embed)
    (nonValue : a.embed.isValue = false) : TermPacket table env (.letE a.embed b.embed) :=
  ⟨rhs.Params × body.Params,
   fun v e w => rhs.valid v e w.1 ∧ body.valid v (pure (rhs.read v e w.1).1,e) w.2,
   fun v e w =>
     let a' := rhs.read v e w.1
     let b' := body.read v (pure a'.1,e) w.2
     (b'.1,Common.rowJoin a'.2 b'.2),
   by
     intro v e out
     let Γ := runtimeBindings env v e
     rw [Typing.letComputed_iff _ _ _ _ _ nonValue]
     constructor
     · rintro ⟨oldA,oldB,first,second,wider⟩
       obtain ⟨pA,okA,lower⟩ := (rhs.exact v e oldA).mp first
       let a' := rhs.read v e pA
       have newer : Typing _ (.mono (pure a'.1) :: Γ) b.embed oldB :=
         C690.CaptureTransport.typing_refines second
           (.cons (.mono ⟨lower.1,Common.rowEmpty_le _⟩) (C690.CaptureTransport.Env.same Γ))
       have model := body.exact v (pure a'.1,e) oldB
       change Typing (SymbolicTyping.semantics table v) (runtimeBindings (pushMono env) v (pure a'.1,e)) b.embed oldB ↔ _ at model
       rw [bindings_push] at model
       obtain ⟨pB,okB,newLower⟩ := model.mp newer
       refine ⟨(pA,pB),⟨okA,okB⟩,le_trans _ _ _ ?_ wider⟩
       exact ⟨newLower.1,fun p ev => ev.elim (fun h => .inl (lower.2 p h)) (fun h => .inr (newLower.2 p h))⟩
     · rintro ⟨⟨pA,pB⟩,⟨okA,okB⟩,wider⟩
       let a' := rhs.read v e pA
       let b' := body.read v (pure a'.1,e) pB
       have first := (rhs.exact v e a').mpr ⟨pA,okA,comp_refl _⟩
       have second := (body.exact v (pure a'.1,e) b').mpr ⟨pB,okB,comp_refl _⟩
       change Typing (SymbolicTyping.semantics table v) (runtimeBindings (pushMono env) v (pure a'.1,e)) b.embed b' at second
       rw [bindings_push] at second
       exact ⟨a',b',first,second,wider⟩⟩

def branch {env : List (RuntimeSlot table E)}
    (g : TermPacket table env a) (l : TermPacket table env b) (r : TermPacket table env c) :
    TermPacket table env (.branch a b c) :=
  ⟨g.Params × l.Params × r.Params,
   fun v e w => (g.valid v e w.1 ∧ Common.Subtype (g.read v e w.1).1 (.base .bool)) ∧
     l.valid v e w.2.1 ∧ r.valid v e w.2.2,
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

def compileVariant : {E : Type} → (env : List (RuntimeSlot table E)) → (t : Resolved 1) →
    Option (TermPacket table env t.embed)
  | _, env, .var j => (compileVar env j).map TermPacket.var
  | _, env, .lit b => some (TermPacket.lit env b)
  | _, env, .lam a =>
    ((compileVariant (pushMono env) a).map TermPacket.lambda).orElse fun _ => closedFallback env (.lam a)
  | _, env, .letE (.lam a) b => do
    let rhs ← compileVariant (pushMono env) a
    let cont ← compileVariant (pushPoly env (asSaved rhs)) b
    return TermPacket.polyLet rhs cont
  | _, env, .letE a b =>
    if nonValue : a.embed.isValue = false then do
      return computed (← compileVariant env a) (← compileVariant (pushMono env) b) nonValue
    else closedFallback env (.letE a b)
  | _, env, .pair a b => do return TermPacket.pair (← compileVariant env a) (← compileVariant env b)
  | _, env, .app (.var j) a => do
    let arg ← compileVariant env a
    (compilePolyCall env j arg).orElse fun _ => do
      return TermPacket.app (TermPacket.var (← compileVar env j)) arg
  | _, env, .app f a => do return TermPacket.app (← compileVariant env f) (← compileVariant env a)
  | _, env, .variant tag value => (compileVariant env value).map (variant tag)
  | _, env, .branch g a b => do return branch (← compileVariant env g) (← compileVariant env a) (← compileVariant env b)
  | _, env, t => closedFallback env t
termination_by structural _ _ t => t

open C690.Interface (Typed Admissible)
open C690.Fragment (Program F)
open C691 (Scheme)

inductive View : Program s n → Type 1 where
  | prior {i : Program s n} : SavedPreview.Outcome i → View i
  | indexed (i : SymbolicEntry.Input n)
      (packet : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed) : View (Program.family i)

def View.answers : {i : Program s n} → View i → List (Scheme i)
  | _, .prior p => p.answers
  | _, .indexed i p => [makeScheme i p]

def resume (i : SymbolicEntry.Input n) : SavedPreview.Outcome (Program.family (s := s) i) →
    View (Program.family (s := s) i)
  | .old (.inherited (.residual _ saved)) =>
    match compileVariant ([] : List (RuntimeSlot i.table Unit)) i.ast with
    | some p => .indexed i p
    | none => .prior (.old (.inherited (.residual i saved)))
  | p => .prior p

def candidate (i : Program s n) : View i :=
  match i with
  | .ground g => .prior (SavedPreview.candidate (.ground g))
  | .family x => resume x (SavedPreview.candidate (.family x))

def View.rejects : {i : Program s n} → View i → Bool
  | _, .prior p => p.rejects
  | _, .indexed _ _ => false

def FixedExact : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i → ∀ v out,
    Typed i v out ↔ ∃ p ∈ (candidate i).answers, p.Up v out

def FixedPrincipal : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i →
    (∃ v out, Typed i v out) → ∃ p ∈ (candidate i).answers, ∀ v out, Typed i v out ↔ p.Up v out

def FixedRejection : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i →
    (candidate i).rejects = true → ∀ v out, ¬ Typed i v out

end Yulang.I144.C693.Structural
