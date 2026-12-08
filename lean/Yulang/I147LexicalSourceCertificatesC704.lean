import Yulang.I147FamilyCapturePublicC704

/-! A shared lexical source decoder for repaired family closures and
plain value-let clients. It extracts binder uses, literal arguments,
record tags, and the previously available declared-identity send
descriptor. No emitter, residual, or typechecking result participates. -/
namespace Yulang.I147.C704.Source

open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I146.C701.Send (Sites)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I146.C702.Records.Policy.Trees (ast)
open Yulang.I146.C703
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared (checked)
open FamilyBoundary (Mode)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def identityBinder : (t : Resolved 1) → Option (PLift (t = Capture.idAst))
  | .lam (.var 0) => some ⟨rfl⟩
  | _ => none

def readClient : (t : Resolved 1) → Option {p : Tree // t = ast p}
  | .var 0 => some ⟨.value,rfl⟩
  | .app (.var 0) (.lit b) => some ⟨.call b,rfl⟩
  | .pair l r => do
    let ⟨p,L⟩ ← readClient l
    let ⟨q,R⟩ ← readClient r
    return ⟨.pair p q,by rw [L,R]; rfl⟩
  | _ => none

theorem finite_lexical_clients_round_trip (t : Tree) :
    readClient (ast t) = some ⟨t,rfl⟩ := by
  induction t with
  | value | call _ => rfl
  | pair l r L R => simp only [ast,readClient,bind,L,R,Option.bind_some,Option.pure_def]

def readRecordBinder (table : List (SymbolicCenter.Ref n)) :
    (term : Resolved 1) → Option {tag : Nat // term = Capture.Lambda (Mode.fields (table := table) tag)}
  | .lam (.record k (.app (.var 1) (.var 0)) .emptyRecord) => some ⟨k,rfl⟩
  | _ => none

def alignedSend (table : List (SymbolicCenter.Ref n)) (term : Resolved 1) :
    Option {p : Sites table // p.input.ast = term} :=
  let i : SymbolicEntry.Input n := ⟨table,term⟩
  match h : SymbolicEntry.discover i with
  | none => none
  | some a =>
    have sound := (SymbolicEntry.discover_exact i a).mp h
    some ⟨⟨a.sites.request,a.sites.handler,a.active,sound.2.2.1,sound.2.2.2⟩,sound.1.symm⟩

structure PairPlan (table : List (SymbolicCenter.Ref n)) (m : Mode) (term : Resolved 1) where
  uses : Tree
  send : Sites table
  writes : term = m.core uses send

def readPair (table : List (SymbolicCenter.Ref n)) (m : Mode) :
    (term : Resolved 1) → Option (PairPlan table m term)
  | .pair a (.app f (.var j)) => do
    if h : j = m.rootIndex then
      let ⟨p,L⟩ ← readClient a
      let ⟨s,head⟩ ← alignedSend table f
      return ⟨p,s,by rw [h,L,← head]; rfl⟩
    else none
  | _ => none

structure FamilyPlan (i : SymbolicEntry.Input n) where
  mode : Mode
  uses : Tree
  send : Sites i.table
  writes : i = mode.input uses send

def decodeFamily : (i : SymbolicEntry.Input n) → Option (FamilyPlan i)
  | ⟨table,.lam (.letE rhs (.letE later clients))⟩ => do
    let ⟨id⟩ ← identityBinder rhs
    let ⟨tag,next⟩ ← readRecordBinder table later
    let ⟨uses,send,core⟩ ← readPair table (.record tag) clients
    return ⟨.record tag,uses,send,by rw [id,next,core]; rfl⟩
  | ⟨table,.lam (.letE rhs clients)⟩ => do
    let ⟨id⟩ ← identityBinder rhs
    let ⟨uses,send,core⟩ ← readPair table .id clients
    return ⟨.id,uses,send,by rw [id,core]; rfl⟩
  | _ => none

def familyScope (i : SymbolicEntry.Input n) : Bool := (decodeFamily i).isSome

def canonicalFamilyRead (m : Mode) (t : Tree) (p : Sites table) :
    Option (Public (Program.family (s := s) (m.input t p))) :=
  let d := FamilyBoundary.draft m t p
  match seen : checked d.allowed d.code with
  | none => none
  | some r => some ⟨r,FamilyBoundary.actual_readback_exact m t p r seen⟩

def readyFamily (i : SymbolicEntry.Input n) (actual : FamilyPlan i) :
    Option (Public (Program.family (s := s) i)) :=
  actual.writes.symm ▸ canonicalFamilyRead (s := s) actual.mode actual.uses actual.send

theorem canonical_family_reader_is_total_on_its_declaration_data
    (m : Mode) (t : Tree) (p : Sites table) :
    (canonicalFamilyRead (s := s) m t p).isSome = true := by
  obtain ⟨r,ran⟩ := FamilyBoundary.the_readback_is_checked_without_inventing_capture_permissions m t p
  unfold canonicalFamilyRead
  dsimp only
  split
  · rename_i missing
    rw [missing] at ran
    contradiction
  · rfl

private theorem transport_isSome {a b : SymbolicEntry.Input n} (eq : a=b)
    (x : Option (Public (Program.family (s := s) a))) :
    (eq ▸ x : Option (Public (Program.family (s := s) b))).isSome = x.isSome := by
  subst b
  rfl

theorem a_source_family_plan_always_gets_checked
    (i : SymbolicEntry.Input n) (p : FamilyPlan i) :
    (readyFamily (s := s) i p).isSome = true :=
  (transport_isSome p.writes.symm _).trans (canonical_family_reader_is_total_on_its_declaration_data _ _ _)

theorem read_plans_only_from_actual_binders_and_sites (i : SymbolicEntry.Input n)
    (ready : familyScope i = true) :
    ∃ (m : Mode) (clients : Tree) (sites : Sites i.table),
      i = m.input clients sites := by
  obtain ⟨q,_⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨q.mode,q.uses,q.send,q.writes⟩

theorem both_family_lexical_controls_have_source_certificates :
    familyScope Yulang.I144.C693.Structural.RecordGap.raw = true ∧
    familyScope Yulang.I144.C692.PolyControls.escapingInput = true := ⟨rfl,rfl⟩

end Yulang.I147.C704.Source
