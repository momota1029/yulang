import Yulang.I146FixedCallbackActualHandoffC703

/-! The per-port closer literally specializes to the old closer
whenever the old uniform grouping can be computed, for every
structural node and ledger. This is a regression theorem about
real emitted code, not mere equivalence of selected examples. -/
namespace Yulang.I146.C703.Masks

open Core.PresenceGeneration (CompTerm RowTerm)
open Yulang.I146.C698.Shared (Name extend)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR Piece Group group group_pieces flatten)

theorem grouping_preserves_the_same_literal_formal_mask_per_port
    (r : RowIR α) (grp : Group α) (ran : group r = some grp) :
    flatten r = pieces (grp.ports.map (fun p => (p,grp.handled))) := by
  simp only [group,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨first,_,ps,gathered,rfl⟩ := ran
  rw [group_pieces _ _ _ gathered]
  simp only [pieces,List.map_map,Function.comp_def]

theorem intersection_of_literal_copies_is_the_original_mask
    (m : List Nat) (ms : List (List Nat)) (has : ms ≠ [])
    (same : ∀ selected ∈ ms, selected = m) : common ms = m := by
  cases ms with
  | nil => contradiction
  | cons a rest =>
    have first := same a List.mem_cons_self
    subst a
    apply List.filter_eq_self.mpr
    intro k hit
    apply List.all_eq_true.mpr
    intro mask mem
    have effect := same mask (List.mem_cons_of_mem _ mem)
    exact List.contains_iff_mem.mpr (effect.symm ▸ hit)

theorem literal_masks_are_recovered_on_every_issued_port [DecidableEq α]
    (ps : List α) (mask : List Nat) (p : α) (seen : p ∈ ps) :
    heads (ps.map (fun q => (q,mask))) p = mask := by
  let xs := ps.map (fun q => (q,mask))
  have issued : p ∈ xs.map Prod.fst := by
    simpa [xs,List.map_map,Function.comp_def] using seen
  apply intersection_of_literal_copies_is_the_original_mask mask _ (seen_port_has_a_nonempty_mask_family xs p issued)
  intro m got
  obtain ⟨q,_,same⟩ := List.mem_map.mp ((mask_occurs_iff xs p m).mp got)
  exact (congrArg Prod.snd same).symm

theorem unchanged_call_spine_fold {σ β : Type} (f g : σ → β → σ) (ls : List β) (init : σ)
    (eq : ∀ a ∈ ls, ∀ acc, f acc a = g acc a) :
    ls.foldl f init = ls.foldl g init := by
  induction ls generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons,eq a List.mem_cons_self]
    exact ih _ (fun b h => eq b (List.mem_cons_of_mem _ h))

theorem the_new_closer_returns_the_identical_code_on_all_old_grouped_ledgers
    (nd : Node n) (st : Build n) (g : Group (Port n)) (grouped : group nd.effects = some g) :
    Masks.close nd st = Yulang.I146.C698.Shared.Assembly.close nd st := by
  let xs := g.ports.map (fun p => (p,g.handled))
  have fromActual := grouping_preserves_the_same_literal_formal_mask_per_port nd.effects g grouped
  have collected : collect (flatten nd.effects) = some xs := by
    rw [fromActual]
    exact collecting_any_finite_formal_piece_list_recovers_its_masks xs
  have sameNames : xs.map Prod.fst = g.ports := by simp [xs,List.map_map,Function.comp_def]
  unfold Masks.close Yulang.I146.C698.Shared.Assembly.close
  simp only [bind,grouped,collected,Option.bind_some,sameNames]
  split
  · rename_i okay
    cases cs : st.calls with
    | nil => rfl
    | cons first rest =>
      have bound := (Bool.and_eq_true_iff.mp okay).1
      have inverse : samePorts (ports st) g.ports = true := by
        unfold samePorts at *
        exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp bound).2,(Bool.and_eq_true_iff.mp bound).1⟩
      have arg := same_ports_members inverse (.argument : Port n) List.mem_cons_self
      have member (c : Call n) (h : c ∈ st.calls) : Port.site c.site ∈ g.ports :=
        same_ports_members inverse _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,h,rfl⟩))
      have req (c : Call n) (h : c ∈ st.calls) :
          headRow xs (.site c.site) = extend g.handled (.var (.param .tail)) := by
        unfold headRow
        rw [literal_masks_are_recovered_on_every_issued_port _ _ _ (member c h)]
      have initial := req first (cs.symm ▸ List.mem_cons_self)
      have argEq : headRow xs (.argument : Port n) = extend g.handled (.var (.param .tail)) := by
        unfold headRow
        rw [literal_masks_are_recovered_on_every_issued_port _ _ _ arg]
      simp only [permittedCode,Option.pure_def]
      rw [argEq,initial]
      let boundRow : RowTerm (Name (Port n)) := extend g.handled (.var (.param .tail))
      have fold := unchanged_call_spine_fold
        (fun old c => Core.PresenceGeneration.TyTerm.inter old (callRequirement (headRow xs (.site c.site)) c))
        (fun old c => .inter old (callRequirement boundRow c))
        rest (callRequirement boundRow first) (fun c found old => by
          rw [req c (cs.symm ▸ List.mem_cons_of_mem _ found)])
      exact congrArg (fun domain =>
        some (CompTerm.pure (.arrow domain boundRow nd.value (.var (.param .tail))))) fold
  · rfl

end Yulang.I146.C703.Masks
