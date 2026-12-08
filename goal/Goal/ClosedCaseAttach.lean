import Goal.ClosedCaseJoin
import Goal.LexicalWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedCase

def firstFamily : List (Pattern × Expr) → Option Nat
  | [] => none
  | (.ctor family _ _,_)::_ => some family
  | _::rest => firstFamily rest

/-- This use of an empty-table check is specific to a rigid nominal target.
It is not the false empty-table rule for arrows. The producer must be the
same nominal head, bottom, or a union all of whose alternatives qualify. -/
theorem nominal_from_closed_check (source : MonoTy) (family : Nat)
    (h : Accepts CastTable.empty source (.nominal family)) : Subtype source (.nominal family) := by
  cases source with
  | param i => exact nomatch i
  | never => exact Order.never_is_bottom _
  | nominal small =>
    have seen := h 0 (.nominal family) (Or.inl rfl)
    have eq : small = family := by simpa [Probe.holdsAt,Probe.step,CastTable.empty] using seen
    subst small
    exact Order.subtype_refl _
  | union left right =>
    obtain ⟨a,b⟩ := (Order.accepts_union_iff _ _ _ _).mp h
    exact (Order.union_is_join _ _ _).mpr
      ⟨nominal_from_closed_check left family a,nominal_from_closed_check right family b⟩
  | _ =>
    have bad := h 0 (.nominal family) (Or.inl rfl)
    simp [Probe.holdsAt,Probe.step,CastTable.empty] at bad
termination_by sizeOf source
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

abbrev attached (family : Nat) (arms source : Scheme) : Scheme :=
  ⟨arms.parameters+source.parameters,
    .accepts (source.body.subst (fun _ i => .param (Apply.rightIndex arms.parameters i))) (.nominal family)
      :: (join arms source).bounds,
    arms.body.subst (fun _ i => .param (Apply.leftIndex source.parameters i))⟩

theorem attach_pack (family : Nat) (arms source : Scheme) (v u : MonoTy)
    (b : arms.Instance v) (a : source.Instance u) (fits : Accepts CastTable.empty u (.nominal family)) :
    (attached family arms source).Instance v := by
  obtain ⟨m,ok,bounds,eq⟩ := pack arms source v u b a
  change Ty.union ((arms.body.subst (fun _ i => .param (Apply.leftIndex source.parameters i))).subst m)
    ((source.body.subst (fun _ i => .param (Apply.rightIndex arms.parameters i))).subst m) = .union v u at eq
  injection eq with left right
  refine ⟨m,ok,?_,left⟩
  intro c mem
  have live : Apply.Holds m c := by
    rcases List.mem_cons.mp mem with rfl | rest
    · change Accepts CastTable.empty
        ((source.body.subst (fun _ i => .param (Apply.rightIndex arms.parameters i))).subst m) (.nominal family)
      rwa [right]
    · cases c <;> exact bounds _ rest
  cases c <;> exact live

theorem attach_unpack (family : Nat) (arms source : Scheme) (v : MonoTy)
    (checked : (attached family arms source).Instance v) :
    arms.Instance v ∧ ∃ u, source.Instance u ∧ Subtype u (.nominal family) := by
  obtain ⟨a,ok,all,rfl⟩ := checked
  let out := (arms.body.subst (fun _ i => .param (Apply.leftIndex source.parameters i))).subst a
  let scrutinee := (source.body.subst (fun _ i => .param (Apply.rightIndex arms.parameters i))).subst a
  have both : (join arms source).Instance (.union out scrutinee) := by
    refine ⟨a,ok,?_,rfl⟩
    intro p mem
    cases p <;> exact all _ (List.mem_cons_of_mem _ mem)
  obtain ⟨t,u,tInst,uInst,eq⟩ := unpack arms source (.union out scrutinee) both
  injection eq with first last
  have fits : Accepts CastTable.empty scrutinee (.nominal family) := all _ List.mem_cons_self
  rw [last] at fits
  rw [show ((attached family arms source).body.subst a) = out from rfl,first]
  exact ⟨tInst,u,uInst,nominal_from_closed_check u family fits⟩

def tryAttach (family : Nat) (arms source : Scheme) : Option Scheme :=
  let candidate := attached family arms source
  if LexicalWitness.hasWitness candidate then some candidate else none

theorem tryAttach_shape (family : Nat) (arms source result : Scheme)
    (got : tryAttach family arms source = some result) :
    result = attached family arms source ∧ LexicalWitness.hasWitness result = true := by
  unfold tryAttach at got
  dsimp only at got
  split at got
  · cases got
    exact ⟨rfl,‹_›⟩
  · contradiction

end Yulang.Goal.ClosedCase

