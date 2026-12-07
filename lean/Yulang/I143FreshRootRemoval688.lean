import Yulang.I143CrossDecoder688

/-! A chosen fresh root variant cannot account for any genuine
finite demand of the compared type. Its role test is removed by
restricting the role environment, not by assuming role tests absent.
This works for arbitrary observations and arbitrary residual pieces. -/
namespace Yulang.I143.C688.FreshRootRemoval
open Common (Ty Row rowLe)
open CommonFinite (MaskedProbeStep ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.FreshUniversal (everyProbe)
open C685.ArrowShape (E O atStep probe_eq)
open C685.HeadDecision (heads eval eval_ext eval_mono role)
open C679.NoFiniteProbes (tagged)
open ProducerContextual (Head)

theorem root_variant_any (D : T) (j : Nat) (fresh : j ∉ tags D) (e : E)
    (cmp : T → T → Prop) (mask : List Nat) (p : O)
    (seen : MaskedProbeStep rowLe e cmp mask D (.variant j p)) : everyProbe D := by
  induction D generalizing mask with
  | bottom => intro ctx order hidden o; cases o <;> trivial
  | union l r il ir =>
    have hl := il (fun h => fresh (List.mem_append_left _ h)) mask seen.1
    have hr := ir (fun h => fresh (List.mem_append_right _ h)) mask seen.2
    intro ctx order hidden o
    cases o <;> first | trivial | exact ⟨hl ctx order hidden _,hr ctx order hidden _⟩
  | inter l r il ir =>
    have side : everyProbe l ∨ everyProbe r :=
      seen.elim (fun h => Or.inl (il (fun h => fresh (List.mem_append_left _ h)) mask h))
        (fun h => Or.inr (ir (fun h => fresh (List.mem_append_right _ h)) mask h))
    intro ctx order hidden o
    cases o <;> first | trivial | exact (side.elim
      (fun h => Or.inl (h ctx order hidden _)) (fun h => Or.inr (h ctx order hidden _)))
  | mask extra inner ih =>
    have all := ih fresh (mask++extra) seen
    intro ctx order hidden o
    cases o <;> first | trivial | exact all ctx order (hidden++extra) _
  | variant k b => exact False.elim (fresh (seen.1 ▸ List.mem_cons_self))
  | _ => contradiction

theorem impossible_every (D : T) (e : E) (cmp : T → T → Prop) (mask : List Nat)
    (seen : MaskedProbeStep rowLe e cmp mask D .impossible) : everyProbe D := by
  induction D generalizing mask with
  | bottom => intro ctx order hidden o; cases o <;> trivial
  | union l r il ir =>
    have hl := il mask seen.1
    have hr := ir mask seen.2
    intro ctx order hidden o
    cases o <;> first | trivial | exact ⟨hl ctx order hidden _,hr ctx order hidden _⟩
  | inter l r il ir =>
    have side : everyProbe l ∨ everyProbe r := seen.elim (fun h => Or.inl (il mask h)) (fun h => Or.inr (ir mask h))
    intro ctx order hidden o
    cases o <;> first | trivial | exact (side.elim
      (fun h => Or.inl (h ctx order hidden _)) (fun h => Or.inr (h ctx order hidden _)))
  | mask extra inner ih =>
    have all := ih (mask++extra) seen
    intro ctx order hidden o
    cases o <;> first | trivial | exact all ctx order (hidden++extra) _
  | _ => contradiction

theorem head_label (D : T) (j : Nat) (h : Head.variant j ∈ heads D) : j ∈ tags D := by
  induction D with
  | union a b ia ib | inter a b ia ib =>
    rcases List.mem_append.mp h with x | x
    · exact List.mem_append_left _ (ia x)
    · exact List.mem_append_right _ (ib x)
  | mask labels inner ih => exact ih h
  | variant k body =>
    have x : Head.variant j = Head.variant k := List.mem_singleton.mp h
    exact List.mem_cons.mpr (Or.inl (Head.variant.inj x))
  | _ => all_goals simp [heads] at h

theorem fresh_head (D : T) (j : Nat) (fresh : j ∉ tags D) : Head.variant j ∉ heads D :=
  fun h => fresh (head_label D j h)

def eraseRole (e : E) (j : Nat) : E :=
  ⟨e.types,fun k => (e.roles k).filter (fun h => decide (h ≠ Head.variant j))⟩

theorem role_preserved (D : T) (e : E) (j r k : Nat) (fresh : j ∉ tags D) :
    ProbeAt rowLe r e D (.role k) → ProbeAt rowLe r (eraseRole e j) D (.role k) := by
  rw [role,role]
  have same h (mem : h ∈ heads D) :
      decide (h ∈ (eraseRole e j).roles k) = decide (h ∈ e.roles k) := by
    have different : h ≠ Head.variant j := fun same => fresh_head D j fresh (same ▸ mem)
    simp [eraseRole,different]
  rw [eval_ext _ _ _ same]; exact id

theorem role_restored (D : T) (e : E) (j r k : Nat) :
    ProbeAt rowLe r (eraseRole e j) D (.role k) → ProbeAt rowLe r e D (.role k) := by
  rw [role,role]
  exact eval_mono _ _ _ (fun h _ ok => decide_eq_true (List.mem_filter.mp (of_decide_eq_true ok)).1)

theorem drop (Q R : T) (d r j : Nat) (fresh : j ∉ tags Q)
    (seen : ProducerLeAt rowLe r (.inter (Common.observeTy d (tagged j)) R) Q) :
    ProducerLeAt rowLe r R Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o query
  have use := (producerLeAt_iff_probe _ _ _).mp seen
  cases o with
  | trivial => exact CommonFinite.probeAt_trivial _ _
  | role k =>
    let sub := eraseRole e j
    have h := (CommonFinite.probeAt_inter _ _ _ _).mp (use sub (.role k) (role_preserved Q e j r k fresh query))
    rcases h with own | part
    · rw [probe_eq] at own
      have absent : Head.variant j ∉ sub.roles k := by simp [sub,eraseRole]
      apply False.elim
      apply absent
      cases d <;> exact own
    · exact role_restored R e j r k part
  | variant k p =>
    by_cases h : j = k
    · subst k
      have q := query
      rw [probe_eq] at q
      have any := root_variant_any Q j fresh e _ [] p q
      have need : ProbeAt rowLe r e Q .impossible := by rw [probe_eq]; exact any e _ [] _
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp (use e .impossible need) with impossible | part
      · rw [probe_eq] at impossible; cases d <;> contradiction
      · rw [probe_eq] at part ⊢
        exact impossible_every R e _ [] part e _ [] _
    · rcases (CommonFinite.probeAt_inter _ _ _ _).mp (use e _ query) with wrong | ok
      · rw [probe_eq] at wrong
        cases d <;> exact False.elim (h wrong.1)
      · exact ok
  | _ =>
    all_goals
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp (use e _ query) with wrong | ok
      · rw [probe_eq] at wrong
        cases d <;> contradiction
      · exact ok

end Yulang.I143.C688.FreshRootRemoval
