import Yulang.I146LocalDemandModelsC699

/-! A preserved local value and its contravariant argument are read
through the same clipped code, rather than independent witnesses. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C697.Surface (Existing checkTy)

def localKey (j : Nat) : Name (Port n) := .param (.site j)

def clipCode (j : Nat) (calls : List (Call n)) : Code n :=
  let k := localKey j
  ⟨.inter (.var k) (finMeet calls),.var k⟩

def assign (j : Nat) (value : Code n) (x : Name (Port n)) : Code n :=
  if x = localKey j then value else .var x

def correlatedArrow (j : Nat) (cs : List (Call n)) (body : Code n) : Code n :=
  let domain := clipCode j cs
  let ret := body.subst (assign j domain)
  .pure (.arrow domain.ty domain.row ret.ty ret.row)

def closeWithValue (j : Nat) (cs : List (Call n)) (body : Code n) : Option (Code n) :=
  (localArrow j cs body).orElse (fun _ =>
    if noDemandMentions j cs && checkTy body.ty then some (correlatedArrow j cs body) else none)

theorem close_without_value_unchanged (j : Nat) (cs : List (Call n)) (body got : Code n)
    (ok : localArrow j cs body = some got) : closeWithValue j cs body = some got := by
  simp [closeWithValue,ok]

theorem close_value_syntax (j : Nat) (cs : List (Call n)) (body got : Code n)
    (ok : closeWithValue j cs body = some got) :
    localArrow j cs body = some got ∨
      (noDemandMentions j cs = true ∧ Existing body.ty ∧ got = correlatedArrow j cs body) := by
  cases e : localArrow j cs body with
  | some code =>
    have eq : code = got := Option.some.inj ((close_without_value_unchanged j cs body code e).symm.trans ok)
    exact .inl (congrArg some eq)
  | none =>
    simp only [closeWithValue,e,Option.orElse_none] at ok
    split at ok
    · rename_i pass
      have even := Bool.and_eq_true_iff.mp pass
      exact .inr ⟨even.1,(Yulang.I145.C697.Surface.check_exact _).mp even.2,Option.some.inj ok.symm⟩
    · cases ok

end Yulang.I146.C699.Local
