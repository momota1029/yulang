import Yulang.I143TwoIndexSend689

/-! Executable return path for the captured-family fragment. The input
contains the original independently indexed resolved AST and the
resolver-supplied declaration table. The outcome is computed without
a valuation; unresolved shapes are preserved, never rejected globally. -/
namespace Yulang.I143.C689.SymbolicEntry
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I141.C675 (Resolved)
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

structure Sites where
  request : Nat
  handler : Nat
  deriving DecidableEq

def author (a : Sites) : Resolved 1 :=
  .lam (.handler .all a.handler (.request a.request (.lit .unit)) (.var 0)
    (.app (.var 1) (.var 2)))

def readSites : Resolved 1 → Option Sites
  | .lam (.handler .all h (.request r (.lit .unit)) (.var 0) (.app (.var 1) (.var 2))) =>
    some ⟨r,h⟩
  | _ => none

theorem read_written (a : Sites) : readSites (author a) = some a := by cases a; rfl

theorem read_exact (t : Resolved 1) (a : Sites) : readSites t = some a ↔ t = author a := by
  constructor
  · intro hit
    unfold readSites at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      rfl
    · contradiction
  · rintro rfl
    exact read_written a

structure Input (n : Nat) where
  table : List (SymbolicCenter.Ref n)
  ast : Resolved 1

structure Alternative (n : Nat) where
  active : SymbolicCenter.Ref n
  sites : Sites
  original : Resolved 1

inductive Outcome (n : Nat) where
  | symbolic : Alternative n → Outcome n
  | deferred : Input n → Outcome n

def discover (i : Input n) : Option (Alternative n) :=
  match readSites i.ast with
  | none => none
  | some a => match i.table[a.request]?, i.table[a.handler]? with
    | some x, some y => if x = y then some ⟨x,a,i.ast⟩ else none
    | _,_ => none

def infer (i : Input n) : Outcome n :=
  match discover i with
  | some a => .symbolic a
  | none => .deferred i

def Evidence (i : Input n) (a : Alternative n) : Prop :=
  i.ast = author a.sites ∧ a.original = i.ast ∧
  i.table[a.sites.request]? = some a.active ∧
  i.table[a.sites.handler]? = some a.active

theorem discover_exact (i : Input n) (a : Alternative n) :
    discover i = some a ↔ Evidence i a := by
  constructor
  · intro ok
    cases h : readSites i.ast with
    | none => simp [discover,h] at ok
    | some sites =>
      cases req : i.table[sites.request]? with
      | none => simp [discover,h,req] at ok
      | some x =>
        cases hand : i.table[sites.handler]? with
        | none => simp [discover,h,req,hand] at ok
        | some y =>
          by_cases eq : x = y
          · simp [discover,h,req,hand,eq] at ok
            subst a
            exact ⟨(read_exact _ _).mp h,rfl,by simpa only [eq] using req,by simpa only [eq] using hand⟩
          · simp [discover,h,req,hand,eq] at ok
  · intro ⟨form,original,req,hand⟩
    have h := (read_exact _ _).mpr form
    simp only [discover,h,req,hand]
    cases a
    simp_all

theorem returned_exact (i : Input n) (a : Alternative n) :
    infer i = .symbolic a ↔ Evidence i a := by
  rw [← discover_exact i a]
  cases h : discover i <;> simp only [infer,h,Outcome.symbolic.injEq,Option.some.injEq,reduceCtorEq]

theorem unchanged_on_defer (i j : Input n) (h : infer i = .deferred j) : j = i := by
  cases found : discover i with
  | none => simpa only [infer,found,Outcome.deferred.injEq,eq_comm] using h
  | some a => simp only [infer,found,reduceCtorEq] at h

def Alternative.recipe (a : Alternative n) : SymbolicSend.Scheme n := ⟨a.active,a.original⟩
def Alternative.scheme (a : Alternative n) (v : Fin n → Ty) : SymbolicSendEffect.Offer :=
  SymbolicSendEffect.offer a.recipe v
def Alternative.numeric (a : Alternative n) (v : Fin n → Ty) : Computation :=
  (a.scheme v).numeric

end Yulang.I143.C689.SymbolicEntry
