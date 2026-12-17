import Yulang.ChainReplay
import Fresh.UnionNumber

/-!
# What a selected numeric dictionary actually receives

A value supplied by the taken branch can have an exact representation
smaller than its selected dictionary. The conversion is performed at
the use that requires the representation. Inserting or removing any
number of *admissible increasing* intermediate representation tags does
not change the value, even at a binary64 midpoint or overflow.

The single-argument use below is independent of the return type and
effect row of the selected method. The final consumer can observe both.
-/
namespace Yulang.UnifiedInference.NumericDispatch

open Fresh (Base)
open Fresh.Interval.UnionFlow (Value Cast castTo admitted cast_exact)
open AssociatedBounds (atom Admissible)
open DispatchRepresentation (bit atom_contains Wider)
open DispatchChain (Trace arity Required ValidTrace choose denote)

variable {ι : Type} {cap : ι → Base} {cs : Trace ι} {sites : List Nat}
    {a b : Base} {v : Value}

def convert (b : Base) (v : Value) := (castTo [b]).run v

theorem kind_iff : (convert b v).kind = b ↔ v.kind.below b := by
  rw [convert,Cast.kind]
  simpa [admitted] using (cast_exact [b] v.kind).symm

theorem identity (v : Value) : convert v.kind v = v := by cases v <;> rfl

theorem fuse (first : v.kind.below a) (last : a.below b) :
    convert b (convert a v) = convert b v := by
  cases v <;> cases a <;> cases b <;> first | rfl | contradiction

/-- Intermediates in the elaborated value path, including repeated tags. -/
inductive Increases : Base → List Base → Base → Prop where
  | stop {a b : Base} : a.below b → Increases a [] b
  | more {a mid b : Base} {rest : List Base} : a.below mid → Increases mid rest b → Increases a (mid::rest) b

theorem collapse {xs : List Base} (ok : Increases v.kind xs b) :
    convert b (xs.foldl (fun x target => convert target x) v) = convert b v ∧
    (convert b v).kind = b := by
  induction xs generalizing v with
  | nil => cases ok with | stop h => exact ⟨rfl,kind_iff.mpr h⟩
  | cons mid xs ih =>
    cases ok with
    | more valid tail =>
      have first : (convert mid v).kind = mid := kind_iff.mpr valid
      have next : Increases (convert mid v).kind xs b := first.symm ▸ tail
      obtain ⟨eq,kind⟩ := ih next
      have last := kind_iff.mp kind
      rw [first] at last
      rw [List.foldl_cons,eq,fuse valid last]
      exact ⟨rfl,kind_iff.mpr (Base.trans valid last)⟩

theorem target {ξ : ι → Base} (ticket : Required cap cs sites b) (ok : Admissible cap ξ)
    (actual : ∃ i ∈ sites, denote cap cs i ξ (.scalar (bit v.kind))) :
    (convert b v).kind = b := by
  apply kind_iff.mpr
  exact (atom_contains _ _).mp ((ticket.2 ξ ok _).mp actual)

/-- Even when a producer is shared by several reopened schemes, the
concrete payload is converted exactly once before entering the chosen
method. Intermediate tags here do not narrow a value. -/
def invoke {α} (dispatch : Base → Value → α) (b : Base) (v : Value) :=
  dispatch b (convert b v)

theorem enter {ξ : ι → Base} (valid : ValidTrace cs)
    (inside : ∀ i ∈ sites, i < arity cs) (found : choose cap cs sites = some b)
    (ok : Admissible cap ξ)
    (actual : ∃ i ∈ sites, denote cap cs i ξ (.scalar (bit v.kind)))
    {xs : List Base} (through : Increases v.kind xs b) {α} (dispatch : Base → Value → α) :
    (convert b v).kind = b ∧
      invoke dispatch b (xs.foldl (fun x t => convert t x) v) =
        dispatch (convert b v).kind (convert b v) := by
  have h := target ((DispatchChain.exact_iff cap valid inside _).mp found) ok actual
  rw [invoke,(collapse through).1,h]
  exact ⟨rfl,rfl⟩

theorem measured {f : ChainReplay.Frame} {fs : List ChainReplay.Frame}
    {out : ChainReplay.Answer} (checked : ChainReplay.check f fs out)
    {i : Nat} (inside : i < f.snap.edges.size) (observed : out.2.1[i]? = some (some b))
    {ξ : ChainReplay.Name → Base} (ok : Admissible ChainReplay.cap ξ)
    (actual : denote ChainReplay.cap (ChainReplay.calls (f::fs)) i ξ (.scalar (bit v.kind))) :
    (convert b v).kind = b :=
  target ((ChainReplay.checked_key checked inside b).mp observed) ok
    ⟨i,List.mem_singleton_self _,actual⟩

end Yulang.UnifiedInference.NumericDispatch
