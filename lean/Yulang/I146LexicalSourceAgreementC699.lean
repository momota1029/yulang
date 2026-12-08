import Yulang.I146MonomorphicRepairControlsC699

/-! Only reachable bindings influence a resolved source judgment. The
relation is directed and explicitly transports the captured typing
of a polymorphic let, not just monomorphic lookup tables. -/
namespace Yulang.I146.C699.Local.Lexical

open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding BindingTyping BindingLookup Typing SemanticSignature)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C699.Local.Monomorphic (count)

def MapOn (S : List SemanticSignature) (A B : List (Binding s)) (uses : Nat → Prop) : Prop :=
  ∀ i, uses i → ∀ out, BindingLookup S A i out → BindingLookup S B i out

abbrev Respects (S : List SemanticSignature) (A B : List (Binding s)) (term : Resolved s) : Prop :=
  MapOn S A B (fun i => 0 < count i term)

theorem narrowed {S : List SemanticSignature} {A B : List (Binding s)} {P Q : Nat → Prop}
    (r : MapOn S A B P) (incl : ∀ i, Q i → P i) : MapOn S A B Q :=
  fun i e out h => r i (incl i e) out h

theorem push {S : List SemanticSignature} {A B : List (Binding s)} {a b : Binding s}
    {p : Nat → Prop} (head : ∀ out, BindingTyping S a out → BindingTyping S b out)
    (tail : MapOn S A B (fun i => p (i+1))) : MapOn S (a::A) (b::B) p := by
  intro i used out seen
  obtain ⟨hit,atIndex,typed⟩ := seen
  cases i with
  | zero =>
    have eq : hit = a := Option.some.inj atIndex.symm
    subst hit
    exact ⟨b,rfl,head out typed⟩
  | succ i =>
    obtain ⟨k,isThere,ok⟩ := tail i used out ⟨hit,atIndex,typed⟩
    exact ⟨k,isThere,ok⟩

theorem weaken_appended (S : List SemanticSignature) (A more : List (Binding s)) (P : Nat → Prop) :
    MapOn S A (A++more) P := by
  intro i _ out hit
  obtain ⟨b,look,ty⟩ := hit
  have before : i < A.length := (List.getElem?_eq_some_iff.mp look).1
  exact ⟨b,by rw [List.getElem?_append_left before]; exact look,ty⟩

theorem ignores_head {S : List SemanticSignature} {A : List (Binding s)}
    {a b : Binding s} {p : Nat → Prop} (no : ¬ p 0) : MapOn S (a::A) (b::A) p := by
  intro j use out s
  cases j with
  | zero => exact False.elim (no use)
  | succ j => exact s

set_option maxHeartbeats 4500000

theorem typing_respects (S : List SemanticSignature) (t : Resolved s) (A B : List (Binding s))
    (map : Respects S A B t) (out : Computation) (typed : Typing S A t.embed out) :
    Typing S B t.embed out := by
  induction t generalizing A B out with
  | var j =>
    exact (Typing.var_iff _ _ _ _).mpr
      (map j (by simp [count]) _ ((Typing.var_iff _ _ _ _).mp typed))
  | lit b =>
    exact .lit ((Typing.lit_iff _ _ _ _).mp typed)
  | emptyRecord =>
    exact .emptyRecord ((Typing.emptyRecord_iff _ _ _).mp typed)
  | lam t h =>
    obtain ⟨domain,value,body,upper⟩ := (Typing.lam_iff _ _ _ _).mp typed
    apply Typing.lam (b := value) ?_ upper
    exact h _ _ (push (fun _ t => t) (narrowed map (by intro j used; exact used))) _ body
  | app a b ha hb =>
    obtain ⟨x,y,e,f,arg,upper⟩ := (Typing.app_iff _ _ _ _ _).mp typed
    exact .app (ha _ _ (narrowed map (by intro j h; simp only [count]; omega)) _ f)
      (hb _ _ (narrowed map (by intro j h; simp only [count]; omega)) _ arg) upper
  | letE a b ha hb =>
    have rhsMap : Respects S A B a := narrowed map (by intro j h; simp only [count]; omega)
    have tail : MapOn S A B (fun j => 0 < count (j+1) b) :=
      narrowed map (by intro j h; simp only [count]; omega)
    change Typing S A (.letE a.embed b.embed) out at typed
    cases typed with
    | letValue value rhs body =>
      apply Typing.letValue value (ha _ _ rhsMap _ rhs)
      apply hb _ _ (push ?_ tail) _ body
      intro r old
      obtain ⟨typedOld,wide⟩ := (BindingTyping.poly_iff _ _ _ _).mp old
      exact (BindingTyping.poly_iff _ _ _ _).mpr ⟨ha _ _ rhsMap _ typedOld,wide⟩
    | letComputed rhs body upper =>
      exact Typing.letComputed (ha _ _ rhsMap _ rhs) (hb _ _ (push (fun _ t => t) tail) _ body) upper
  | branch c a b hc ha hb =>
    obtain ⟨e,x,y,tc,ta,tb,upper⟩ := (Typing.branch_iff _ _ _ _ _ _).mp typed
    exact .branch (hc _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ tc)
      (ha _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ ta)
      (hb _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ tb) upper
  | pair a b ha hb =>
    obtain ⟨x,y,l,r,upper⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
    exact .pair (ha _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ l)
      (hb _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ r) upper
  | fst a ha =>
    obtain ⟨x,y,e,l,upper⟩ := (Typing.fst_iff _ _ _ _).mp typed
    exact .fst (b := y) (ha _ _ map _ l) upper
  | snd a ha =>
    obtain ⟨x,y,e,l,upper⟩ := (Typing.snd_iff _ _ _ _).mp typed
    exact .snd (a := x) (ha _ _ map _ l) upper
  | record k a b ha hb =>
    obtain ⟨x,y,l,r,width,upper⟩ := (Typing.record_iff _ _ _ _ _ _).mp typed
    exact .record (ha _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ l)
      (hb _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ r) width upper
  | field k a ha =>
    obtain ⟨x,e,l,upper⟩ := (Typing.field_iff _ _ _ _ _).mp typed
    exact .field (ha _ _ map _ l) upper
  | variant k a ha =>
    obtain ⟨x,l,upper⟩ := (Typing.variant_iff _ _ _ _ _).mp typed
    exact .variant (ha _ _ map _ l) upper
  | request op a ha =>
    obtain ⟨d,found,v,r,payload,x,y⟩ := (Typing.request_iff _ _ _ _ _).mp typed
    exact .request (locals := v) found (ha _ _ map _ payload) x y
  | boundary p a ha =>
    obtain ⟨x,l,v,r⟩ := (Typing.boundary_iff _ _ _ _ _).mp typed
    exact .boundary (ha _ _ map _ l) v r
  | handler p op a b c ha hb hc =>
    obtain ⟨sig,found,permitted,x,y,ta,tb,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    apply (Typing.handler_iff _ _ _ _ _ _ _ _).mpr
    refine ⟨sig,found,permitted,x,y,
      ha _ _ (narrowed map (by intro i h; simp only [count]; omega)) _ ta,
      hb _ _ (push (fun _ t => t) (narrowed map (by intro i h; simp only [count]; omega))) _ tb,?_⟩
    intro v
    obtain ⟨z,t,above,row⟩ := arms v
    refine ⟨z,hc _ _ ?_ _ t,above,row⟩
    exact push (fun _ t => t) (push (fun _ t => t)
      (narrowed map (by intro i h; change 0 < count (i+2) c at h; simp only [count]; omega)))

theorem adding_unobserved_suffix (S : List SemanticSignature) (t : Resolved s)
    (A more : List (Binding s)) (out : Computation) :
    Typing S A t.embed out → Typing S (A++more) t.embed out :=
  typing_respects S t A (A++more) (weaken_appended S A more _) out

theorem unused_binding_can_change (S : List SemanticSignature) (t : Resolved s)
    (Γ : List (Binding s)) (a b : Binding s) (ignored : count 0 t = 0) (out : Computation) :
    Typing S (a::Γ) t.embed out ↔ Typing S (b::Γ) t.embed out := by
  have no : ¬ 0 < count 0 t := by omega
  exact ⟨typing_respects S t _ _ (ignores_head no) out,
    typing_respects S t _ _ (ignores_head no) out⟩

end Yulang.I146.C699.Local.Lexical
