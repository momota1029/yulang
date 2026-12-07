import Yulang.I143RowDNF686

/-! A proper common output cap suffices; unbounded input rows are allowed. -/
namespace Yulang.I143.C686.ProperOutputCap
open C685.ArrowShape (E O probe_eq)
open Common (Row rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches product probe_exact)

/-- Only output rows matter in this obstruction. -/
def Capped (cap : Row) : T → Prop
  | .arrow a _ b ro => rowLe ro cap ∧ Capped cap a ∧ Capped cap b
  | .union a b | .inter a b | .pair a b | .record _ a b
    | .recordDefault _ a b => Capped cap a ∧ Capped cap b
  | .variant _ a | .mask _ a => Capped cap a
  | _ => True

theorem branch_empty (cap : Row) (t : T) (ok : Capped cap t) :
    ∀ C ∈ branches t, ∀ d ∈ C, Capped cap d := by
  induction t with
  | bottom =>
    intro C selected d inside
    have eq : C = [] := List.mem_singleton.mp selected
    subst C
    cases inside
  | arrow a ri b ro =>
    intro C selected d inside
    have eq : C = [a] := List.mem_singleton.mp selected
    subst C
    obtain rfl := List.mem_singleton.mp inside
    exact ok.2.1
  | union l r il ir =>
    intro C selected d inside
    obtain ⟨left,lm,h⟩ := List.mem_flatMap.mp selected
    obtain ⟨right,rm,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp inside with lm2 | rm2
    · exact il ok.1 left lm d lm2
    · exact ir ok.2 right rm d rm2
  | inter l r il ir =>
    intro C selected d inside
    rcases List.mem_append.mp selected with left | right
    · exact il ok.1 C left d inside
    · exact ir ok.2 C right d inside
  | mask m t ih => exact ih ok
  | base | top | pair | emptyRecord | exactEmpty | record | recordDefault | variant =>
    intro _ mem
    cases mem

theorem meet_empty (cap : Row) (C : List T) (all : ∀ d ∈ C, Capped cap d) :
    Capped cap (C681.ArgumentProjection.branchMeet C) := by
  induction C with
  | nil => trivial
  | cons x C ih =>
    exact ⟨all x List.mem_cons_self,ih (fun d h => all d (List.mem_cons_of_mem _ h))⟩

private theorem step_empty (cap : Row) (t : T) (ok : Capped cap t) (e : E) (a : T → T → Prop)
    (h : List Nat)
    (seen : MaskedProbeStep rowLe e a h t (.arrowResult .trivial)) :
    MaskedProbeStep rowLe e a h t (.arrowOutputRow cap) := by
  induction t generalizing h with
  | union l r il ir => exact ⟨il ok.1 h seen.1,ir ok.2 h seen.2⟩
  | inter l r il ir => exact seen.elim (fun s => Or.inl (il ok.1 h s)) (fun s => Or.inr (ir ok.2 h s))
  | mask more t ih => exact ih ok (h ++ more) seen
  | arrow a ri b ro =>
    exact ok.1
  | bottom => trivial
  | _ => contradiction

theorem output_when_shape (cap : Row) (t : T) (ok : Capped cap t) (r : Nat) (e : E)
    (seen : ProbeAt rowLe r e t (.arrowResult .trivial)) :
    ProbeAt rowLe r e t (.arrowOutputRow cap) := by
  rw [probe_eq] at seen ⊢
  exact step_empty cap t ok e _ [] seen

open C685.HeadDecision (without onlyArrow)
open C681.Rectangles (accepts branchHolds)
open C685.RowSeparator (inner)
open C685.ArrowShape (rowAll)

def acceptsDomain (D : T) : Bool := !without D && !onlyArrow D

theorem exact (cap : Row) (missing : ∃ p, ¬ cap p) (D : T) (ok : Capped cap D) (d r : Nat) :
    ProducerLeAt rowLe r (Common.observeTy d (inner rowAll)) D ↔ acceptsDomain D = true := by
  have exp : acceptsDomain D = true ↔ without D = false ∧ onlyArrow D = false := by
    unfold acceptsDomain
    cases without D <;> cases onlyArrow D <;> decide
  rw [exp]
  constructor
  · intro cmp
    have compare := (producerLeAt_iff_probe _ _ _).mp cmp
    have no : without D = false := by
      cases status : without D
      · rfl
      · have want := (C685.HeadDecision.test_without D r 0).mpr status
        have fail := compare (C685.HeadDecision.roleEnv D) (.role 0) want
        rw [C685.RowSeparator.inner_obs,probe_eq] at fail
        exact False.elim (C685.HeadDecision.no_arrow_here D 0 fail)
    have noShape : onlyArrow D = false := by
      cases status : onlyArrow D
      · rfl
      · let e : E := ⟨fun _ => .top,fun _ => []⟩
        have want := output_when_shape cap D ok r e ((C685.HeadDecision.shape D e r).mpr status)
        have fail := compare e (.arrowOutputRow cap) want
        rw [C685.RowSeparator.inner_obs,probe_eq] at fail
        obtain ⟨p,hp⟩ := missing
        exact False.elim (hp (fail p trivial))
    exact ⟨no,noShape⟩
  · rintro ⟨no,noShape⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    have arrows (o : O) (is : C685.EmptyRows.arrowTest o) (h : ProbeAt rowLe r e D o) : False := by
      have required := C685.HeadDecision.arrow_requires D e r o is h
      rw [noShape] at required
      contradiction
    have rest (o : O) (is : C685.HeadDecision.ordinary o) (h : ProbeAt rowLe r e D o) : False := by
      have required := C685.HeadDecision.ordinary_requires D e r o is h
      rw [no] at required
      contradiction
    cases o with
    | trivial => exact CommonFinite.probeAt_trivial _ _
    | role k =>
      rw [C685.RowSeparator.inner_obs,probe_eq]
      exact C685.HeadDecision.role_needs_arrow D e r k no h
    | _ =>
      all_goals
        first
        | exact False.elim (arrows _ (by trivial) h)
        | exact False.elim (rest _ (by trivial) h)

def decideBranch (Q : T) : Bool := (branches Q).any (fun B => B.all acceptsDomain)

theorem branch_exact (cap : Row) (missing : ∃ p, ¬ cap p) (Q : T) (ok : Capped cap Q) (d r : Nat) :
    accepts r (Common.observeTy d (inner rowAll)) (branches Q) ↔
      decideBranch Q = true := by
  unfold decideBranch accepts branchHolds
  rw [List.any_eq_true]
  constructor
  · rintro ⟨B,b,yes⟩
    exact ⟨B,b,List.all_eq_true.mpr (fun t mt => (exact cap missing t (branch_empty cap Q ok B b t mt) d r).mp
      (yes t mt))⟩
  · rintro ⟨B,b,yes⟩
    exact ⟨B,b,fun t mt => (exact cap missing t (branch_empty cap Q ok B b t mt) d r).mpr
      (List.all_eq_true.mp yes t mt)⟩

end Yulang.I143.C686.ProperOutputCap
