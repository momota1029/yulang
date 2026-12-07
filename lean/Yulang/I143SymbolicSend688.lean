import Yulang.I143SymbolicCenter688

/-! A separately named symbolic, single-declaration source receipt.
The parser/resolver supplies declaration identity and family-center names.
The inspection only reads an existing body and those source references;
it takes no candidate, output type, valuation or solver assignment.
The receipt's independent checking theorem does not assert that C677
returns such schemes. -/
namespace Yulang.I143.C688.SymbolicSend
open Yulang.I143.C687
open SymbolicCenter (Ref GroundMatch)
open Common (Ty Row Subtype rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

def body : Resolved 1 := (FixedSend.input 0 (.base .int)).body

def shape : Resolved 1 → Bool
  | .lam (.handler .all 0 (.request 0 (.lit .unit)) (.var 0) (.app (.var 1) (.var 2))) => true
  | _ => false

theorem body_yes : shape body = true := rfl
theorem shape_exact (t : Resolved 1) : shape t = true → t = body := by
  fun_cases shape t <;> simp [body,FixedSend.input]

structure Source (n : Nat) where
  declared : Nat
  request : Ref n
  handler : Ref n
  expr : Resolved 1

def checked (s : Source n) : Bool :=
  shape s.expr && (decide (s.request.declaration = s.declared) &&
    decide (s.request = s.handler))

theorem links (s : Source n) (p : checked s = true) :
    s.expr = body ∧ s.request.declaration = s.declared ∧ s.request = s.handler := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨shape_exact s.expr p.1,p.2⟩

structure Scheme (n : Nat) where
  request : Ref n
  source : Resolved 1

def compile (s : Source n) : Option (Scheme n) :=
  if checked s then some ⟨s.request,s.expr⟩ else none

def instanceTy (S : Scheme n) (e : Fin n → Ty) : Computation :=
  FixedSend.minimum S.request.declaration (e S.request.center)

def Judgement (s : Source n) (e : Fin n → Ty) (out : Computation) : Prop :=
  GroundMatch e s.request s.handler ∧
  Typing [FixedSend.sig s.declared (e s.handler.center)] [] s.expr.embed out

theorem receipt_derived (s : Source n) (S : Scheme n) (h : compile s = some S) :
    checked s = true ∧ S.request = s.request ∧ S.source = s.expr := by
  unfold compile at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨‹checked s = true›,rfl,rfl⟩
  · contradiction

theorem actual_body_model (s : Source n) (S : Scheme n) (ret : compile s = some S)
    (e : Fin n → Ty) (out : Computation) :
    Judgement s e out ↔ Comp.le Common.model (instanceTy S e) out := by
  obtain ⟨pass,req,src⟩ := receipt_derived s S ret
  obtain ⟨code,decl,center⟩ := links s pass
  have handlerDecl : s.handler.declaration = s.declared := (congrArg Ref.declaration center.symm).trans decl
  suffices Typing [FixedSend.sig s.declared (e s.handler.center)] [] FixedSend.lambda out ↔
      Comp.le Common.model (FixedSend.minimum s.declared (e s.handler.center)) out by
    simp only [Judgement,instanceTy,req,code,center,handlerDecl]
    exact ⟨fun p => this.mp p.2,
      fun h => ⟨SymbolicCenter.reflexive e s.handler,this.mpr h⟩⟩
  exact FixedSend.semantic_minimum _ _ _

theorem forall_instances (s : Source n) (S : Scheme n) (ret : compile s = some S)
    (e : Fin n → Ty) : Judgement s e (instanceTy S e) :=
  (actual_body_model s S ret e _).mpr (C679.LetEta.comp_refl _)

theorem two_use_sites_share (s : Source n) (S : Scheme n) (ret : compile s = some S)
    (e : Fin n → Ty) :
    e s.request.center = e s.handler.center ∧
    instanceTy S e = FixedSend.minimum s.declared (e s.handler.center) := by
  obtain ⟨pass,req,_⟩ := receipt_derived s S ret
  obtain ⟨_,decl,center⟩ := links s pass
  have handlerDecl : s.handler.declaration = s.declared := (congrArg Ref.declaration center.symm).trans decl
  exact ⟨by rw [center],by simp only [instanceTy,req,center,handlerDecl]⟩

theorem common_source_ref_instantiation (s : Source n) (S : Scheme n) (ret : compile s = some S)
    (e : Fin n → Ty) :
    SymbolicCenter.GroundMatch e s.request s.handler ∧
      S.request = s.request ∧ S.source = s.expr := by
  obtain ⟨pass,req,source⟩ := receipt_derived s S ret
  have same := (links s pass).2.2
  exact ⟨by rw [same]; exact SymbolicCenter.reflexive _ _,req,source⟩

end Yulang.I143.C688.SymbolicSend
