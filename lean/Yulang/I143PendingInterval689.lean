import Yulang.I143BaseOrder689

/-! Pending lower bound for the literal-resume source fragment.
The AST stores a literal, not a chosen family instance. The outer
continuation receives an explicit obligation before any valuation.
An exact finite-base closer is a separate later operation. -/
namespace Yulang.I143.C689.PendingInterval
open Yulang.I143.C687
open Yulang.I143.C688
open SymbolicEntry (Input Sites)
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.Inference (Base)
open Yulang.I141.C675 (Resolved)

structure Code where
  sites : Sites
  argument : Base
  deriving DecidableEq

def author (k : Code) : Resolved 1 :=
  .lam (.handler .all k.sites.handler (.request k.sites.request (.lit .unit)) (.var 0)
    (.app (.var 1) (.lit k.argument)))

def read : Resolved 1 → Option Code
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.app (.var 1) (.lit b))) =>
    some ⟨⟨r,h⟩,b⟩
  | _ => none

theorem source_exact (t : Resolved 1) (c : Code) : read t = some c ↔ t = author c := by
  constructor
  · intro hit
    unfold read at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      rfl
    · contradiction
  · rintro rfl
    cases c
    rfl

structure Interval (n : Nat) where
  code : Code
  active : SymbolicCenter.Ref n
  original : Resolved 1

def inspect (i : Input n) : Option (Interval n) :=
  match read i.ast with
  | none => none
  | some c => match i.table[c.sites.request]?, i.table[c.sites.handler]? with
    | some x,some y => if x = y then some ⟨c,x,i.ast⟩ else none
    | _,_ => none

def Authenticated (i : Input n) (r : Interval n) : Prop :=
  i.ast = author r.code ∧ r.original = i.ast ∧
    i.table[r.code.sites.request]? = some r.active ∧ i.table[r.code.sites.handler]? = some r.active

theorem inspect_exact (i : Input n) (r : Interval n) :
    inspect i = some r ↔ Authenticated i r := by
  constructor
  · intro ok
    cases h : read i.ast with
    | none => simp [inspect,h] at ok
    | some c =>
      cases req : i.table[c.sites.request]? with
      | none => simp [inspect,h,req] at ok
      | some x =>
        cases hand : i.table[c.sites.handler]? with
        | none => simp [inspect,h,req,hand] at ok
        | some y =>
          by_cases eq : x = y
          · simp [inspect,h,req,hand,eq] at ok
            subst r
            exact ⟨(source_exact _ _).mp h,rfl,by simpa only [eq] using req,hand⟩
          · simp [inspect,h,req,hand,eq] at ok
  · intro ⟨form,origin,req,hand⟩
    have h := (source_exact _ _).mpr form
    simp only [inspect,h,req,hand]
    cases r
    simp_all

def Interval.Holds (r : Interval n) (v : Fin n → Ty) : Prop :=
  Subtype (.base r.code.argument) (v r.active.center)

def Interval.minimum (r : Interval n) (v : Fin n → Ty) : Computation :=
  LiteralResume.minimum r.active.declaration (v r.active.center)

theorem exact_typing (i : Input n) (r : Interval n) (found : inspect i = some r)
    (v : Fin n → Ty) (c : Computation) :
    Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed c ↔
    r.Holds v ∧ Comp.le Common.model (r.minimum v) c := by
  obtain ⟨code,_,rq,hd⟩ := (inspect_exact i r).mp found
  rw [code]
  exact LiteralResume.lambda_exact _ _ _ _ _ _ _
    (SymbolicTyping.declarations_found i.table v _ _ rq)
    (SymbolicTyping.declarations_found i.table v _ _ hd) _ _

theorem model_exact (i : Input n) (r : Interval n) (found : inspect i = some r)
    (v : Fin n → Ty) :
    r.Holds v ↔ ∃ c, Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed c :=
  ⟨fun bound => ⟨r.minimum v,(exact_typing i r found v _).mpr ⟨bound,C679.LetEta.comp_refl _⟩⟩,
    fun ⟨c,ht⟩ => ((exact_typing i r found v c).mp ht).1⟩

inductive Response (s n : Nat) where
  | prior : OuterSymbolic.Response s n → Response s n
  | pending : Interval n → Response s n

def infer (i : Input n) : Response s n :=
  match inspect i with
  | some r => .pending r
  | none => .prior (OuterSymbolic.infer (.family i))

def closeBase (r : Interval n) (v : Fin n → Base) : Option Computation :=
  if r.code.argument = v r.active.center then some (r.minimum (FiniteGroundFamilies.value v)) else none

theorem closeBase_exact (r : Interval n) (v : Fin n → Base) (c : Computation) :
    closeBase r v = some c ↔ r.Holds (FiniteGroundFamilies.value v) ∧ c = r.minimum (FiniteGroundFamilies.value v) := by
  simp only [closeBase,Interval.Holds,FiniteGroundFamilies.value,BaseOrder.base_iff]
  split
  · rename_i key
    simp only [Option.some.injEq,key,true_and,eq_comm]
  · rename_i no
    simp only [reduceCtorEq,no,false_and]

theorem closeBase_principal (i : Input n) (r : Interval n) (found : inspect i = some r)
    (v : Fin n → Base) (p : Computation) (closed : closeBase r v = some p) (c : Computation) :
    Typing (SymbolicTyping.semantics i.table (FiniteGroundFamilies.value v)) [] i.ast.embed c ↔
    Comp.le Common.model p c := by
  obtain ⟨ok,eq⟩ := (closeBase_exact r v p).mp closed
  rw [eq,exact_typing i r found]
  exact ⟨And.right,fun above => ⟨ok,above⟩⟩

end Yulang.I143.C689.PendingInterval
