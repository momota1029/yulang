import Yulang.I146SharedCallbackReadbackC701

/-! Decide the source-only coverage claim. This is not an inference
dispatcher: the executable compiler is the existing ordinary
constructor pass with grouped row closure. -/
namespace Yulang.I146.C701.Callback

open CommonEffectRequestGeneration (Permission)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I146.C700.Conformance (FamilyExact)

def mkLeaf (table : List (SymbolicCenter.Ref n)) (key op : Nat) (perm : Permission) (b : Inference.Base) :
    Option {p : Trace table key // p.ast =
      .handler perm op (.app (.var 0) (.lit .unit)) (.var 0) (.lit b)} :=
  if inside : op < table.length then
    let ref := table[op]
    if id : ref.declaration = key then
      if allowed : perm.allows key = true then
        some ⟨.leaf op ref (List.getElem?_eq_getElem inside) id perm allowed b,rfl⟩
      else none
    else none
  else none

theorem mkLeaf_accepts (table : List (SymbolicCenter.Ref n)) (key op : Nat)
    (ref : SymbolicCenter.Ref n) (lookup : table[op]? = some ref) (matchKey : ref.declaration = key)
    (perm : Permission) (allowed : perm.allows key = true) (b : Inference.Base) :
    (mkLeaf table key op perm b).isSome = true := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp lookup
  simp [mkLeaf,inside,matchKey,allowed]

def parse (table : List (SymbolicCenter.Ref n)) (key : Nat) :
    (body : Resolved 1) → Option {p : Trace table key // p.ast = body}
  | .handler perm op (.app (.var 0) (.lit .unit)) (.var 0) (.lit b) => mkLeaf table key op perm b
  | .pair a b => do
    let l ← parse table key a
    let r ← parse table key b
    return ⟨.pair l.val r.val,by rw [Trace.ast,l.property,r.property]⟩
  | _ => none

theorem read_accepts_every_trace {table : List (SymbolicCenter.Ref n)} (p : Trace table key) :
    (parse table key p.ast).isSome = true := by
  induction p with
  | leaf op ref found id perm allowed b =>
    exact mkLeaf_accepts table key op ref found id perm allowed b
  | pair l r il ir =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp il
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ir
    simp [Trace.ast,parse,ha,hb,bind,Option.pure_def]

def firstLookup (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Option Nat
  | .pair a _ => firstLookup table a
  | .handler _ op _ _ _ => table[op]?.map (·.declaration)
  | _ => none

theorem first_is_common {table : List (SymbolicCenter.Ref n)} (p : Trace table key) :
    firstLookup table p.ast = some key := by
  induction p with
  | leaf op ref found id perm allowed b => simp [Trace.ast,firstLookup,found,id]
  | pair l r il ir => exact il

def membership (i : SymbolicEntry.Input n) : Bool :=
  match i.ast with
  | .lam body => match firstLookup i.table body with
    | none => false
    | some key => (parse i.table key body).isSome
  | _ => false

theorem complete_membership {table : List (SymbolicCenter.Ref n)} (p : Trace table key) :
    membership p.input = true := by
  simp only [membership,Trace.input,first_is_common]
  exact read_accepts_every_trace p

theorem membership_is_source_only (i : SymbolicEntry.Input n) :
    membership i = true ↔ ∃ (key : Nat) (p : Trace i.table key), p.input = i := by
  constructor
  · intro inside
    obtain ⟨table,ast⟩ := i
    cases ast with
    | lam b =>
      cases h : firstLookup table b with
      | none => simp [membership,h] at inside
      | some key =>
        have read : (parse table key b).isSome = true := by simpa only [membership,h] using inside
        obtain ⟨p,ok⟩ := Option.isSome_iff_exists.mp read
        exact ⟨key,p.val,by rw [Trace.input,p.property]⟩
    | _ => cases inside
  · rintro ⟨_,p,h⟩
    exact h ▸ complete_membership p

theorem membership_implies_actual_checked (i : SymbolicEntry.Input n) (h : membership i = true) :
    FamilyExact i := by
  obtain ⟨_,p,same⟩ := (membership_is_source_only i).mp h
  exact same ▸ any_callback_trace_is_an_actual_checked_scheme p

end Yulang.I146.C701.Callback
