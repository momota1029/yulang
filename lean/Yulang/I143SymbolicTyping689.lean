import Yulang.I143SymbolicEntry689

/-! Independent typing for the addressed send fragment. Ask whether
the unchanged resolved term is typable at *every* family valuation.
The proof does not use an inferred type or decoded certificate as
a premise of this declarative condition. -/
namespace Yulang.I143.C689.SymbolicTyping
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Alternative Sites author readSites)
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing SemanticSignature)
open Core.PresenceGeneration (Comp)

def semantics (table : List (SymbolicCenter.Ref n)) (v : Fin n → Ty) : List SemanticSignature :=
  table.map fun r => FixedSend.sig r.declaration (v r.center)

def TypingAt (i : Input n) (v : Fin n → Ty) (out : Computation) : Prop :=
  ∃ a : Sites, ∃ x y : SymbolicCenter.Ref n,
    i.ast = author a ∧ i.table[a.request]? = some x ∧ i.table[a.handler]? = some y ∧
    SymbolicCenter.GroundMatch v x y ∧ Typing (semantics i.table v) [] i.ast.embed out

def Uniform (i : Input n) : Prop := ∀ v, ∃ out, TypingAt i v out

def Aligned (i : Input n) : Prop :=
  ∃ a : Sites, ∃ x : SymbolicCenter.Ref n,
    i.ast = author a ∧ i.table[a.request]? = some x ∧ i.table[a.handler]? = some x

theorem only_sites {a b : Sites} (eq : author a = author b) : a = b := by
  have q := congrArg readSites eq
  rw [SymbolicEntry.read_written,SymbolicEntry.read_written] at q
  exact Option.some.inj q

theorem declarations_found (table : List (SymbolicCenter.Ref n)) (v : Fin n → Ty)
    (k : Nat) (x : SymbolicCenter.Ref n) (h : table[k]? = some x) :
    (semantics table v)[k]? = some (FixedSend.sig x.declaration (v x.center)) := by
  simp only [semantics,List.getElem?_map,h,Option.map_some]

theorem exact_when_aligned (i : Input n) (a : Alternative n) (e : SymbolicEntry.Evidence i a)
    (v : Fin n → Ty) (c : Computation) :
    TypingAt i v c ↔ Comp.le Common.model (a.numeric v) c := by
  obtain ⟨form,_,rq,hd⟩ := e
  have h := TwoIndexSend.lambda_exact (semantics i.table v) a.sites.request a.sites.handler
    a.active.declaration (v a.active.center)
    (declarations_found i.table v _ _ rq) (declarations_found i.table v _ _ hd) c
  have sem : Typing (semantics i.table v) [] i.ast.embed c ↔ Comp.le Common.model (a.numeric v) c := by
    rw [form]
    exact h
  constructor
  · rintro ⟨_,_,_,_,_,_,_,typed⟩
    exact sem.mp typed
  · intro above
    exact ⟨a.sites,a.active,a.active,form,rq,hd,SymbolicCenter.reflexive _ _,sem.mpr above⟩

theorem uniform_implies_alignment (i : Input n) (h : Uniform i) : Aligned i := by
  obtain ⟨_,a,x,y,form,rq,hd,_,_⟩ := h (fun _ => .bottom)
  have all v : SymbolicCenter.GroundMatch v x y := by
    obtain ⟨_,a',x',y',form',rq',hd',same,_⟩ := h v
    have slots : a = a' := only_sites (form.symm.trans form')
    subst a'
    have ex := Option.some.inj (rq.symm.trans rq')
    have ey := Option.some.inj (hd.symm.trans hd')
    exact ex.symm ▸ ey.symm ▸ same
  have same := (SymbolicCenter.same_name_exact x y).mp all
  exact ⟨a,x,form,rq,by simpa only [same] using hd⟩

theorem aligned_returns (i : Input n) (h : Aligned i) :
    ∃ a, SymbolicEntry.infer i = .symbolic a := by
  obtain ⟨s,x,form,rq,hd⟩ := h
  exact ⟨⟨x,s,i.ast⟩,(SymbolicEntry.returned_exact _ _).mpr ⟨form,rfl,rq,hd⟩⟩

theorem returned_has_minimum (i : Input n) (a : Alternative n)
    (ret : SymbolicEntry.infer i = .symbolic a) (v : Fin n → Ty) :
    TypingAt i v (a.numeric v) :=
  (exact_when_aligned i a ((SymbolicEntry.returned_exact i a).mp ret) v _).mpr (C679.LetEta.comp_refl _)

theorem returns_iff_uniform (i : Input n) :
    (∃ a, SymbolicEntry.infer i = .symbolic a) ↔ Uniform i :=
  ⟨fun ⟨a,ret⟩ v => ⟨a.numeric v,returned_has_minimum i a ret v⟩,
    fun h => aligned_returns i (uniform_implies_alignment i h)⟩

def Soundness : Prop := ∀ n (i : Input n) (a : Alternative n),
    SymbolicEntry.infer i = .symbolic a →
    ∀ (v : Fin n → Ty) (c : Computation),
      Comp.le Common.model (a.numeric v) c → TypingAt i v c

def Completeness : Prop := ∀ n (i : Input n), Uniform i →
    ∀ (v : Fin n → Ty) (c : Computation), TypingAt i v c →
      ∃ a, SymbolicEntry.infer i = .symbolic a ∧ Comp.le Common.model (a.numeric v) c

def Principality : Prop := ∀ n (i : Input n), Uniform i →
    ∃ a, SymbolicEntry.infer i = .symbolic a ∧ ∀ (v : Fin n → Ty) (c : Computation),
       TypingAt i v c ↔ Comp.le Common.model (a.numeric v) c

theorem sound : Soundness := by
  intro n i a ret v c sub
  exact (exact_when_aligned i a ((SymbolicEntry.returned_exact i a).mp ret) v c).mpr sub

theorem complete : Completeness := by
  intro n i h v c typed
  obtain ⟨a,ret⟩ := (returns_iff_uniform i).mpr h
  exact ⟨a,ret,(exact_when_aligned i a ((SymbolicEntry.returned_exact i a).mp ret) v c).mp typed⟩

theorem principal : Principality := by
  intro n i h
  obtain ⟨a,ret⟩ := (returns_iff_uniform i).mpr h
  exact ⟨a,ret,exact_when_aligned i a ((SymbolicEntry.returned_exact i a).mp ret)⟩

end Yulang.I143.C689.SymbolicTyping
