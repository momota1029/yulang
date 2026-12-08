import Yulang.I146BatchStreamC700

/-! The fresh numeric sites of the actual named code agree with the
independent source's finite list of local instantiations. Every list
of semantic witnesses is realizable by one valuation of those sites. -/
namespace Yulang.I146.C700.Batch

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call Draft gatherEnv gather_split_inverse)
open Yulang.I146.C698.Shared.Assembly.Higher (demand)
open Yulang.I143.C689.CapturedBatch (input)
open Yulang.I145.C697.Arrow (fnValue)
open Common (rowEmpty rowJoin)

def materialized (uses : List Bool) : Draft 1 :=
  ⟨[],.pure (.arrow ((callStream uses 0).foldr (fun c rest => .inter (demand c) rest) .top)
    (.var rootName) (tupleCode uses 0).ty .empty)⟩

namespace Proof

abbrev SemanticSites := Yulang.I145.C697.Batch.Sites
open Yulang.I145.C697.Batch (requiresType resultTy closureResult batch_models)

def indexModels : (uses : List Bool) → Nat → (Port 1 → Computation) → SemanticSites uses
  | [],_,_ => .nil
  | _::tail,j,ρ => .cons (ρ (.site j)) (ρ (.site (j+1))) (indexModels tail (j+2) ρ)

def asBatch (j : Nat) (ρ : Port 1 → Computation) : Yulang.I145.C697.Batch.Slot → Computation
  | .cap => ρ .argument
  | .ignored k => ρ (.site (j+2*k))
  | .item k => ρ (.site (j+2*k+1))

theorem advance_as_batch (j : Nat) (ρ : Port 1 → Computation) :
    Yulang.I145.C697.Batch.rest (asBatch j ρ) = asBatch (j+2) ρ := by
  funext p
  cases p with
  | cap => rfl
  | item k =>
    change ρ (.site (j+2*(k+1)+1)) = ρ (.site ((j+2)+2*k+1))
    congr 2
    omega
  | ignored k =>
    change ρ (.site (j+2*(k+1))) = ρ (.site ((j+2)+2*k))
    congr 2
    omega

theorem index_models_equal (uses : List Bool) (j : Nat) (ρ : Port 1 → Computation) :
    indexModels uses j ρ = Yulang.I145.C697.Batch.sitesFrom uses (asBatch j ρ) := by
  induction uses generalizing j with
  | nil => rfl
  | cons b tail ih =>
    rw [indexModels,Yulang.I145.C697.Batch.sitesFrom,advance_as_batch,ih]
    simp only [asBatch,Nat.mul_zero,Nat.add_zero]

theorem supports_generic_sites (cap : Common.Row) (d : SemanticSites uses) :
    Yulang.I145.C697.Batch.sitesFrom uses (Yulang.I145.C697.Batch.fromSites cap d) = d := by
  induction d with
  | nil => rfl
  | @cons bs b a c ds ih =>
    have moved : Yulang.I145.C697.Batch.rest (Yulang.I145.C697.Batch.fromSites cap (.cons (b := b) a c ds)) =
        Yulang.I145.C697.Batch.fromSites cap ds := by
      funext v
      cases v <;> rfl
    rw [Yulang.I145.C697.Batch.sitesFrom,moved,ih]
    rfl

theorem from_recovered_labels (cap : Common.Row) (d : SemanticSites uses) :
    ∃ ρ : Port 1 → Computation, (ρ .argument).2 = cap ∧ indexModels uses 0 ρ = d := by
  let γ := Yulang.I145.C697.Batch.fromSites cap d
  refine ⟨gatherEnv γ,rfl,?_⟩
  have same : asBatch 0 (gatherEnv γ) = γ := by
    have split : asBatch 0 (gatherEnv γ) = Yulang.I146.C698.Shared.Assembly.splitEnv (gatherEnv γ) := by
      funext p
      cases p <;> simp [asBatch,Yulang.I146.C698.Shared.Assembly.splitEnv]
    rw [split,gather_split_inverse]
  rw [index_models_equal,same]
  exact supports_generic_sites cap d

theorem call_stream_matches (uses : List Bool) (j : Nat) (ρ : Port 1 → Computation) :
    ((callStream uses j).foldr (fun c rest => TyTerm.inter (demand c) rest) .top).eval
      Common.model (decode 1 ρ) = requiresType (indexModels uses j ρ) := by
  induction uses generalizing j with
  | nil => rfl
  | cons b tail ih =>
    simp only [callStream,List.foldr_cons,TyTerm.eval,indexModels,requiresType,ih]
    rfl

theorem tuple_stream_matches (uses : List Bool) (j : Nat) (ρ : Port 1 → Computation)
    (f : Computation) (share : f.2 = (ρ .argument).2) :
    (tupleCode uses j).ty.eval Common.model (decode 1 ρ) = resultTy f (indexModels uses j ρ) := by
  induction uses generalizing j with
  | nil => rfl
  | cons b tail ih =>
    simp only [tupleCode,CompTerm.pure,TyTerm.eval,indexModels,resultTy]
    rw [ih]
    congr 1
    change Common.arrow (ρ (.site j)).1 (ρ (.site j)).2
      (Common.pair (ρ (.site (j+1))).1 (.base .unit))
      (rowJoin (rowJoin (ρ .argument).2 (ρ (.site (j+1))).2)
        (rowJoin (Yulang.I145.C697.Batch.effect b) rowEmpty)) =
      Common.arrow (ρ (.site j)).1 (ρ (.site j)).2
        (Common.pair (ρ (.site (j+1))).1 (.base .unit))
        (rowJoin (rowJoin f.2 (ρ (.site (j+1))).2) (Yulang.I145.C697.Batch.effect b))
    rw [share,Yulang.I145.C697.Emitter.join_empty_right]

theorem materialized_exact_eval (uses : List Bool) (ρ : Port 1 → Computation) :
    (materialized uses).code.eval Common.model (decode 1 ρ) =
      closureResult (ρ .argument).2 (indexModels uses 0 ρ) := by
  change fnValue
    (((callStream uses 0).foldr (fun c rest => TyTerm.inter (demand c) rest) .top).eval Common.model (decode 1 ρ),
      (ρ .argument).2)
    ((tupleCode uses 0).ty.eval Common.model (decode 1 ρ),rowEmpty) rowEmpty = _
  rw [call_stream_matches,tuple_stream_matches uses 0 ρ
    (requiresType (indexModels uses 0 ρ),(ρ .argument).2) rfl]
  rfl

theorem arbitrary_finite_batch_all_models (b : Bool) (bs : List Bool) (out : Computation) :
    Declarative (input (b::bs)) out ↔ ∃ ρ, Comp.le Common.model
      ((materialized (b::bs)).code.eval Common.model (decode 1 ρ)) out := by
  rw [batch_models]
  constructor
  · rintro ⟨cap,d,h⟩
    obtain ⟨ρ,r,atSites⟩ := from_recovered_labels cap d
    refine ⟨ρ,?_⟩
    rw [materialized_exact_eval,r,atSites]
    exact h
  · rintro ⟨ρ,h⟩
    rw [materialized_exact_eval] at h
    exact ⟨(ρ .argument).2,indexModels (b::bs) 0 ρ,h⟩

end Proof
end Yulang.I146.C700.Batch
