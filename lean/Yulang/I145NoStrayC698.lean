import Yulang.I145VisitBoundsC698

/-! No generated local is reinterpreted as a fixed input when closing
the actual head-flow ledger. This is stronger than merely checking the
success cases for a few fixtures. -/
namespace Yulang.I145.C698.Alloc

open Core.PresenceGeneration
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots cleanCode cleanTy cleanRow)
open Yulang.I145.C697.Heads
open Yulang.I141.C675 (Resolved)

theorem joinWithoutEmpty_subset (a b : RowTerm α) (x : α)
    (mem : x ∈ rowSlots (Yulang.I145.C696.Readback.joinWithoutEmpty a b)) :
    x ∈ rowSlots (.join a b) := by
  cases a <;> cases b <;> first
    | exact mem
    | exact List.mem_append_left _ mem
    | exact List.mem_append_right _ mem

theorem cleanRow_subset (r : RowTerm α) (x : α)
    (mem : x ∈ rowSlots (cleanRow r)) : x ∈ rowSlots r := by
  induction r with
  | empty => exact mem
  | var _ => exact mem
  | join a b ha hb =>
    have found := joinWithoutEmpty_subset (cleanRow a) (cleanRow b) x mem
    exact (List.mem_append.mp found).elim (fun h => List.mem_append_left _ (ha h))
      (fun h => List.mem_append_right _ (hb h))

theorem cleanTy_subset (t : TyTerm α) (x : α)
    (mem : x ∈ typeSlots (cleanTy t)) : x ∈ typeSlots t := by
  induction t <;> simp only [cleanTy,typeSlots,List.mem_append] at mem ⊢
  case arrow a ar b br ha hb =>
    rcases mem with ((m | m) | m) | m
    · exact .inl (.inl (.inl (ha m)))
    · exact .inl (.inl (.inr (cleanRow_subset ar x m)))
    · exact .inl (.inr (hb m))
    · exact .inr (cleanRow_subset br x m)
  all_goals first
    | assumption
    | solve_by_elim
    | rename_i a b ha hb
      exact mem.elim (fun h => .inl (ha h)) (fun h => .inr (hb h))

def VisibleList (ls : List (Names (Rigid n) cut)) : Prop :=
  ∀ a ∈ ls, visibleName a = true

theorem cutoff_classifies (cut : Nat) (name : Name n) (h : Below cut name) :
    visibleName (classify cut name) = true := by
  cases name with
  | operation _ => rfl
  | parameter s =>
    cases s with
    | center _ => rfl
    | localSlot j =>
      change j < cut at h
      simp [classify,h,visibleName]

theorem code_renames_into_public (cut : Nat) (original : Code n) (h : WC cut original) :
    VisibleList (codeSlots (original.rename (classify cut))) := by
  intro x mem
  change x ∈ typeSlots (original.ty.rename _) ++ rowSlots (original.row.rename _) at mem
  rw [ty_rename_names,row_rename_names,← List.map_append] at mem
  obtain ⟨k,f,eq⟩ := List.mem_map.mp mem
  have p := (List.mem_append.mp f).elim (h.1 k) (h.2 k)
  exact eq ▸ cutoff_classifies cut k p

theorem joined_named (keys : List Nat) (a : Names (Rigid n) cut)
    (h : a ∈ rowSlots (joins (keys.map (fun k => .var (.operation k))))) :
    visibleName a = true := by
  induction keys with
  | nil => cases h
  | cons k ks ih =>
    simp only [List.map_cons,joins,rowSlots,List.mem_append,List.mem_singleton] at h
    exact h.elim (fun eq => eq.symm ▸ rfl) ih

theorem substitution_keeps_names (p : Problem cut) (x : Names (Rigid n) cut)
    (given : visibleName x = true) :
    VisibleList (codeSlots (substitution p x)) := by
  intro z has
  cases x with
  | operation d =>
    have eq : z = Yulang.I145.C697.Named.Slot.operation d := by simpa [substitution,codeSlots,CompTerm.var,typeSlots,rowSlots] using has
    exact eq.symm ▸ given
  | parameter x =>
    cases x with
    | inl c =>
      have eq : z = Yulang.I145.C697.Named.Slot.parameter (Sum.inl c) := by
        simpa [substitution,codeSlots,CompTerm.var,typeSlots,rowSlots] using has
      exact eq.symm ▸ given
    | inr i =>
      change z ∈ [.parameter (.inr i)] ++ rowSlots (propagatedSlot p i) at has
      rcases List.mem_append.mp has with one | spec
      · obtain rfl := List.mem_singleton.mp one
        rfl
      · simp only [propagatedSlot,rowSlots,List.mem_append] at spec
        rcases spec with heads | localOnly
        · exact joined_named _ z heads
        · rw [row_rename_names] at localOnly
          obtain ⟨k,_,rfl⟩ := List.mem_map.mp localOnly
          rfl

theorem substituted_visible (p : Problem cut) (t : CompTerm (Names (Rigid n) cut))
    (yes : VisibleList (codeSlots t)) :
    VisibleList (codeSlots (t.subst (substitution p))) := by
  intro z mem
  rcases List.mem_append.mp mem with l | r
  · obtain ⟨k,here,uses⟩ := ty_subst_names t.ty _ z l
    exact substitution_keeps_names p k (yes k (List.mem_append_left _ here)) z uses
  · obtain ⟨k,here,uses⟩ := row_subst_names t.row _ z r
    exact substitution_keeps_names p k (yes k (List.mem_append_right _ here)) z
      (List.mem_append_right _ uses)

theorem cleanCode_visible (t : CompTerm (Names (Rigid n) cut))
    (yes : VisibleList (codeSlots t)) :
    VisibleList (codeSlots (cleanCode t)) := by
  intro z mem
  rcases List.mem_append.mp mem with l | r
  · exact yes z (List.mem_append_left _ (cleanTy_subset t.ty z l))
  · exact yes z (List.mem_append_right _ (cleanRow_subset t.row z r))

theorem closed_row_pipeline_names {n s : Nat} (table : Table n) (t : Resolved s) (z : RawRead n)
    (ran : run table t = some z) : VisibleList (codeSlots z.after.body) := by
  obtain ⟨visitRan,closeRan⟩ := actual_visited_ledger table t z ran
  have bounds := (closed_visited_bound table t z.limit z.before visitRan).1
  unfold closeRows eliminate at closeRan
  split at closeRan
  · have same : transformed (partition (packet z.limit z.before).needs).1
        (residual (packet z.limit z.before)) = z.after := Option.some.inj closeRan
    rw [← same]
    apply cleanCode_visible
    apply substituted_visible
    exact code_renames_into_public _ _ bounds
  · cases closeRan

theorem checked_can_never_hide_slot (table : Table n) (t : Resolved s) (z : Ready n)
    (ran : FiniteAdapter.preview table t = some z) : visible z = true := by
  unfold FiniteAdapter.preview at ran
  cases h : run table t with
  | none => simp [h] at ran
  | some data =>
    have final : finalize data = some z := by simpa [h] using ran
    unfold finalize at final
    split at final
    · cases pass : Yulang.I145.C697.Surface.checked data.after.body with
      | none => simp [pass] at final
      | some out =>
        simp [pass] at final
        obtain rfl := final.symm
        apply List.all_eq_true.mpr
        intro item mem
        apply cleanCode_visible _ (closed_row_pipeline_names table t data h) item
        exact List.mem_eraseDups.mp mem
    · cases final

end Yulang.I145.C698.Alloc
