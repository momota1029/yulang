import Yulang.I146OutwardRelocationC700

/-! Syntax-level relocation affects only calls mentioning this owner.
A verified earlier prefix is kept literally byte-for-byte by this
transformation; result-site identities are never changed. -/
namespace Yulang.I146.C700.Relocation

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I146.C699.Local (assign clipCode localKey)

theorem row_identity_on_used (r : RowTerm α) (h : α → CompTerm α)
    (fixed : ∀ a ∈ rowSlots r, h a = .var a) : r.subst h = r := by
  induction r with
  | empty => rfl
  | var a =>
    change (h a).row = .var a
    rw [fixed a List.mem_cons_self]
    rfl
  | join a b ea eb =>
    simp only [RowTerm.subst]
    rw [ea (fun x m => fixed x (List.mem_append_left _ m)),
      eb (fun x m => fixed x (List.mem_append_right _ m))]

theorem type_identity_on_used (t : TyTerm α) (h : α → CompTerm α)
    (fixed : ∀ a ∈ typeSlots t, h a = .var a) : t.subst h = t := by
  induction t with
  | var a =>
    change (h a).ty = .var a
    rw [fixed a List.mem_cons_self]; rfl
  | union a b ea eb | inter a b ea eb | pair a b ea eb | record _ a b ea eb | recordDefault _ a b ea eb =>
    simp only [TyTerm.subst]
    rw [ea (fun x m => fixed x (List.mem_append_left _ m)),
      eb (fun x m => fixed x (List.mem_append_right _ m))]
  | variant _ a e | required _ a e =>
    have c := e fixed
    simp only [TyTerm.subst,c]
  | arrow a ar b br ea eb =>
    have v₁ := ea (fun x m => fixed x (by simp [typeSlots,m]))
    have v₂ := eb (fun x m => fixed x (by simp [typeSlots,m]))
    have r₁ := row_identity_on_used ar h (fun x m => fixed x (by simp [typeSlots,m]))
    have r₂ := row_identity_on_used br h (fun x m => fixed x (by simp [typeSlots,m]))
    simp only [TyTerm.subst,v₁,v₂,r₁,r₂]
  | _ => rfl

theorem code_identity_on_used (c : CompTerm α) (h : α → CompTerm α)
    (fixed : ∀ a ∈ codeSlots c, h a = .var a) : c.subst h = c := by
  have t := type_identity_on_used c.ty h (fun x m => fixed x (List.mem_append_left _ m))
  have r := row_identity_on_used c.row h (fun x m => fixed x (List.mem_append_right _ m))
  cases c
  simp only [CompTerm.subst,CompTerm.mk.injEq]
  exact ⟨t,r⟩

theorem absent_call_unchanged (j : Nat) (inner : List (Call n)) (q : Call n)
    (absent : localKey j ∉ codeSlots q.input) : rewire j inner q = q := by
  have fit := code_identity_on_used q.input (assign j (clipCode j inner)) (fun x present => by
    have no : x ≠ localKey j := fun eq => absent (eq ▸ present)
    simp [assign,no])
  unfold rewire
  rw [fit]

theorem older_calls_unchanged (j : Nat) (inner prior later : List (Call n))
    (priorSafe : ∀ q ∈ prior, localKey j ∉ codeSlots q.input) :
    (prior ++ later).map (rewire j inner) = prior ++ later.map (rewire j inner) := by
  rw [List.map_append]
  congr 1
  calc
    prior.map (rewire j inner) = prior.map id := List.map_congr_left (fun q mem => absent_call_unchanged j inner q (priorSafe q mem))
    _ = prior := List.map_id _

theorem identities_unchanged (j : Nat) (inner later : List (Call n)) :
    (later.map (rewire j inner)).map Call.site = later.map Call.site := by
  rw [List.map_map]
  rfl

def counterVariance (slot : Nat) : Call 1 :=
  let name := localKey slot
  ⟨.pure (.arrow (.var name) (.var name) (.base .unit) .empty),slot+1⟩

theorem real_negative_occurrence_requires_relocation :
    Yulang.I146.C699.Local.ClosedHigher.PairProbe.pairGuard 0 (counterVariance 0) = false ∧
      (rewire 0 [] (counterVariance 0)).input.ty =
      .arrow (.inter (.var (localKey 0)) .top) (.var (localKey 0)) (.base .unit) .empty :=
  ⟨rfl,rfl⟩

end Yulang.I146.C700.Relocation
