import Yulang.I146LocalMultiCallC698

/-! Lexical call targets are distinct from their fresh result slots.
Local closure construction keeps the old immediate row; only the
contravariant value is replaced by the meet of all demanded arrows. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Call Value conjunction CallArrows finite_local_call_saturation)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C698.Shared.Assembly.Higher (reserve demand)
open Common (Row Ty)

inductive DemandTarget (n : Nat) where
  | outer
  | formal (index : Nat)
  deriving DecidableEq, Repr

def DemandTarget.name : DemandTarget n → Name (Port n)
  | .outer => .param .argument
  | .formal j => .param (.site j)

structure Demand (n : Nat) where
  owner : DemandTarget n
  call : Call n
  deriving Repr

def matchOwner (j : Nat) (d : Demand n) : Bool := d.owner == .formal j

def owned (j : Nat) (ds : List (Demand n)) : List (Call n) :=
  (ds.filter (matchOwner j)).map Demand.call

def withheld (j : Nat) (ds : List (Demand n)) : List (Demand n) :=
  ds.filter (!matchOwner j ·)

def absentFromValue [DecidableEq α] (a : α) : TyTerm α → Bool
  | .var x => x != a
  | .pair x y | .union x y | .inter x y | .record _ x y | .recordDefault _ x y | .arrow x _ y _ =>
    absentFromValue a x && absentFromValue a y
  | .variant _ x | .required _ x => absentFromValue a x
  | _ => true

def finMeet (calls : List (Call n)) : Value n :=
  calls.foldr (fun c rest => .inter (demand c) rest) .top

def noDemandMentions (j : Nat) (calls : List (Call n)) : Bool :=
  let named : Name (Port n) := .param (.site j)
  calls.all (fun q => !(codeSlots q.input).contains named && q.site != j)

def localArrow (slot : Nat) (ls : List (Call n)) (body : Code n) : Option (Code n) :=
  let key : Name (Port n) := .param (.site slot)
  if ls.isEmpty then
    some (.pure (.arrow (.var key) (.var key) body.ty body.row))
  else if noDemandMentions slot ls && absentFromValue key body.ty then
    some (.pure (.arrow (finMeet ls) (.var key) body.ty body.row))
  else none

theorem owned_iff (j : Nat) (ds : List (Demand n)) (q : Call n) :
    q ∈ owned j ds ↔ ∃ d ∈ ds, d.owner = .formal j ∧ d.call = q := by
  simp [owned,matchOwner,List.mem_map,List.mem_filter,and_assoc]

theorem withheld_iff (j : Nat) (ds : List (Demand n)) (d : Demand n) :
    d ∈ withheld j ds ↔ d ∈ ds ∧ d.owner ≠ .formal j := by
  simp [withheld,matchOwner]

theorem owned_append (j : Nat) (first rest : List (Demand n)) :
    owned j (first++rest) = owned j first ++ owned j rest := by
  simp [owned,List.filter_append,List.map_append]

theorem withheld_append (j : Nat) (first rest : List (Demand n)) :
    withheld j (first++rest) = withheld j first ++ withheld j rest := by
  simp [withheld,List.filter_append]

theorem local_arrow_no_local (j : Nat) (body : Code n) :
    localArrow j [] body = some (.pure (.arrow (.var (.param (.site j))) (.var (.param (.site j)))
      body.ty body.row)) := rfl

theorem noDemandMentions_iff (j : Nat) (cs : List (Call n)) :
    noDemandMentions j cs = true ↔ ∀ call ∈ cs,
      Name.param (Port.site j) ∉ codeSlots call.input ∧ call.site ≠ j := by
  simp [noDemandMentions,List.all_eq_true]

end Yulang.I146.C699.Local
