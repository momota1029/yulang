import Yulang.I143ShallowBoundary689

/-! The checked alias residual does not repeat an inferred candidate.
It keeps the two original references. Its models are exactly the
valuations for which the independent checked-family typing exists. -/
namespace Yulang.I143.C689.SymbolicResidual
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Sites readSites author)
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

structure Alias (n : Nat) where
  sites : Sites
  request : SymbolicCenter.Ref n
  handler : SymbolicCenter.Ref n

def Alias.Holds (r : Alias n) (v : Fin n → Ty) : Prop :=
  SymbolicCenter.GroundMatch v r.request r.handler

def Alias.SameModels (a b : Alias n) : Prop := ∀ v, a.Holds v ↔ b.Holds v

def inspect (i : Input n) : Option (Alias n) :=
  match readSites i.ast with
  | none => none
  | some a => match i.table[a.request]?,i.table[a.handler]? with
    | some x,some y => some ⟨a,x,y⟩
    | _,_ => none

def certified (i : Input n) (r : Alias n) : Prop :=
  i.ast = author r.sites ∧
    i.table[r.sites.request]? = some r.request ∧ i.table[r.sites.handler]? = some r.handler

theorem inspect_exact (i : Input n) (r : Alias n) :
    inspect i = some r ↔ certified i r := by
  constructor
  · intro h
    cases body : readSites i.ast with
    | none => simp [inspect,body] at h
    | some a =>
      cases req : i.table[a.request]? with
      | none => simp [inspect,body,req] at h
      | some x =>
        cases hand : i.table[a.handler]? with
        | none => simp [inspect,body,req,hand] at h
        | some y =>
          simp [inspect,body,req,hand] at h
          subst r
          exact ⟨(SymbolicEntry.read_exact _ _).mp body,req,hand⟩
  · intro ⟨body,req,hand⟩
    have h := (SymbolicEntry.read_exact _ _).mpr body
    simp only [inspect,h,req,hand]

def Alias.minimum (r : Alias n) (v : Fin n → Ty) : Computation :=
  ShallowBoundary.mixedMinimum r.request.declaration (v r.request.center) (v r.handler.center)

theorem judgement_exact (i : Input n) (r : Alias n) (read : inspect i = some r)
    (v : Fin n → Ty) (out : Computation) :
    SymbolicTyping.TypingAt i v out ↔
      r.Holds v ∧ Comp.le Common.model (r.minimum v) out := by
  obtain ⟨code,req,hand⟩ := (inspect_exact i r).mp read
  have typed :
      CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed out ↔
      Comp.le Common.model (r.minimum v) out := by
    rw [code]
    exact ShallowBoundary.lambda_exact _ _ _ _ _ _ _
      (SymbolicTyping.declarations_found i.table v _ _ req)
      (SymbolicTyping.declarations_found i.table v _ _ hand) out
  constructor
  · rintro ⟨s,x,y,body,request,handler,holds,judgement⟩
    have sEq := SymbolicTyping.only_sites (body.symm.trans code)
    subst s
    have eqx := Option.some.inj (request.symm.trans req)
    have eqy := Option.some.inj (handler.symm.trans hand)
    subst x
    subst y
    exact ⟨holds,typed.mp judgement⟩
  · rintro ⟨holds,above⟩
    exact ⟨r.sites,r.request,r.handler,code,req,hand,holds,typed.mpr above⟩

theorem private_models (i : Input n) (r : Alias n) (read : inspect i = some r)
    (v : Fin n → Ty) :
    r.Holds v ↔ ∃ out, SymbolicTyping.TypingAt i v out :=
  ⟨fun yes => ⟨r.minimum v,(judgement_exact i r read v _).mpr ⟨yes,C679.LetEta.comp_refl _⟩⟩,
    fun ⟨out,h⟩ => ((judgement_exact i r read v out).mp h).1⟩

def swapped (r : Alias n) : Alias n :=
  ⟨⟨r.sites.handler,r.sites.request⟩,r.handler,r.request⟩

theorem symmetric_models (r : Alias n) : r.SameModels (swapped r) :=
  fun v => ⟨SymbolicCenter.symmetric v _ _,SymbolicCenter.symmetric v _ _⟩

theorem matches_all (r : Alias n) : (∀ v, r.Holds v) ↔ r.request = r.handler :=
  SymbolicCenter.same_name_exact _ _

end Yulang.I143.C689.SymbolicResidual
