import Yulang.I143CorrelatedTransfer685

namespace Yulang.I143.C685.EmptyRows
open ArrowShape (E O probe_eq)
open Common (Row rowLe rowEmpty)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches product probe_exact)

/-- Only output rows matter in this obstruction. -/
def Empty : T → Prop
  | .arrow a _ b ro => ro = rowEmpty ∧ Empty a ∧ Empty b
  | .union a b | .inter a b | .pair a b | .record _ a b
    | .recordDefault _ a b => Empty a ∧ Empty b
  | .variant _ a | .mask _ a => Empty a
  | _ => True

theorem branch_empty (t : T) (ok : Empty t) :
    ∀ C ∈ branches t, ∀ d ∈ C, Empty d := by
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

theorem meet_empty (C : List T) (all : ∀ d ∈ C, Empty d) :
    Empty (C681.ArgumentProjection.branchMeet C) := by
  induction C with
  | nil => trivial
  | cons x C ih =>
    exact ⟨all x List.mem_cons_self,ih (fun d h => all d (List.mem_cons_of_mem _ h))⟩

private theorem step_empty (t : T) (ok : Empty t) (e : E) (a : T → T → Prop)
    (h : List Nat)
    (seen : MaskedProbeStep rowLe e a h t (.arrowResult .trivial)) :
    MaskedProbeStep rowLe e a h t (.arrowOutputRow rowEmpty) := by
  induction t generalizing h with
  | union l r il ir => exact ⟨il ok.1 h seen.1,ir ok.2 h seen.2⟩
  | inter l r il ir => exact seen.elim (fun s => Or.inl (il ok.1 h s)) (fun s => Or.inr (ir ok.2 h s))
  | mask more t ih => exact ih ok (h ++ more) seen
  | arrow a ri b ro =>
    exact (ok.1.symm ▸ Common.rowLe_refl rowEmpty : rowLe ro rowEmpty)
  | bottom => trivial
  | _ => contradiction

theorem output_when_shape (t : T) (ok : Empty t) (r : Nat) (e : E)
    (seen : ProbeAt rowLe r e t (.arrowResult .trivial)) :
    ProbeAt rowLe r e t (.arrowOutputRow rowEmpty) := by
  rw [probe_eq] at seen ⊢
  exact step_empty t ok e _ [] seen

/-- A finite nonarrow cover of the root role observations. It ignores
records' payloads, not their record shape. -/
def cover : T → T
  | .union a b | .inter a b => .inter (cover a) (cover b)
  | .mask _ t => cover t
  | .base v => .base v
  | .pair _ _ => .pair .top .top
  | .emptyRecord | .exactEmpty | .record .. | .recordDefault .. => .emptyRecord
  | .variant k _ => .variant k .top
  | .bottom | .top | .arrow .. => .top

private theorem step_cover_shape (t : T) (e : E) (a : T → T → Prop) :
    ¬ MaskedProbeStep rowLe e a [] (cover t) (.arrowResult .trivial) := by
  induction t <;> simp_all [cover,MaskedProbeStep]

theorem cover_shape (t : T) (r : Nat) (e : E) :
    ¬ ProbeAt rowLe r e (cover t) (.arrowResult .trivial) := by
  rw [probe_eq]
  exact step_cover_shape t e _

private theorem step_role (t : T) (e : E) (a : T → T → Prop) (h : List Nat) (k : Nat)
    (seen : MaskedProbeStep rowLe e a h t (.role k)) :
    MaskedProbeStep rowLe e a [] (cover t) (.role k) ∨
      MaskedProbeStep rowLe e a h t (.arrowResult .trivial) := by
  induction t generalizing h with
  | union l r il ir =>
    rcases il h seen.1 with cl | sl
    · exact Or.inl (Or.inl cl)
    · rcases ir h seen.2 with cr | sr
      · exact Or.inl (Or.inr cr)
      · exact Or.inr ⟨sl,sr⟩
  | inter l r il ir =>
    rcases seen with sl | sr
    · exact (il h sl).elim (fun c => Or.inl (Or.inl c)) (fun s => Or.inr (Or.inl s))
    · exact (ir h sr).elim (fun c => Or.inl (Or.inr c)) (fun s => Or.inr (Or.inr s))
  | mask more t ih => exact ih (h ++ more) seen
  | bottom | arrow => exact Or.inr (by simp [MaskedProbeStep])
  | top => contradiction
  | _ => exact Or.inl seen

def arrowTest : O → Prop
  | .arrowArgument _ | .arrowResult _ | .arrowInputRow _ | .arrowOutputRow _ => True
  | _ => False

private theorem step_shape (t : T) (e : E) (a : T → T → Prop) (h : List Nat) (o : O)
    (ty : arrowTest o) (p : MaskedProbeStep rowLe e a h t o) :
    MaskedProbeStep rowLe e a h t (.arrowResult .trivial) := by
  induction t generalizing h with
  | union l r il ir =>
    cases o <;> simp only [arrowTest,MaskedProbeStep] at ty p ⊢ <;>
      first | contradiction | exact ⟨il h p.1,ir h p.2⟩
  | inter l r il ir =>
    cases o <;> simp only [arrowTest,MaskedProbeStep] at ty p ⊢ <;>
      first | contradiction | exact p.elim (fun x => Or.inl (il h x)) (fun x => Or.inr (ir h x))
  | mask more t ih =>
    cases o <;> simp only [arrowTest,MaskedProbeStep] at ty p ⊢ <;>
      first | contradiction | exact ih (h ++ more) p
  | bottom | arrow => simp [MaskedProbeStep]
  | _ => cases o <;> contradiction

/-- If an empty-row domain is satisfied by the semantic weak arrow,
it is already satisfied by a definable non-arrow cover. -/
theorem escapes (t : T) (ok : Empty t)
    (comp : ProducerLeAt rowLe 0 (Common.observeTy 1 ArrowShape.weak) t) :
    ProducerLeAt rowLe 0 (cover t) t := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  have nshape : ¬ ProbeAt rowLe 0 e t (.arrowResult .trivial) := by
    intro shape
    have absurd := (producerLeAt_iff_probe _ _ _).mp comp e (.arrowOutputRow rowEmpty)
      (output_when_shape t ok 0 e shape)
    have full : rowLe ArrowShape.rowAll rowEmpty := absurd
    exact full (0,[]) trivial
  have hWeak := (producerLeAt_iff_probe _ _ _).mp comp e o h
  cases o with
  | trivial => exact CommonFinite.probeAt_trivial _ _
  | role k =>
    rw [probe_eq] at h nshape ⊢
    exact (step_role t e _ [] k h).resolve_right nshape
  | _ =>
    all_goals
      first | contradiction | exact False.elim (nshape (step_shape t e _ [] _ (by trivial) h))

theorem nonrepresentable (Q : T) (ok : Empty Q) :
    ¬ (ProducerLeAt rowLe 1 Q (Common.observeTy 2 RankOne.candidate) ∧
      ProducerLeAt rowLe 1 (Common.observeTy 2 RankOne.candidate) Q) := by
  rintro ⟨qLess,kLess⟩
  let S := Common.observeTy 1 ArrowShape.weak
  let e : E := ⟨fun _ => S,fun _ => []⟩
  have kSeen : ProbeAt rowLe 1 e (Common.observeTy 2 RankOne.candidate) (.arrowArgument 0) :=
    fun _ _ h => h
  have seen := (producerLeAt_iff_probe _ _ _).mp qLess e (.arrowArgument 0) kSeen
  obtain ⟨C,mem,domains⟩ := (probe_exact Q 0 e 0).mp seen
  let D := C681.ArgumentProjection.branchMeet C
  have dok : Empty D := meet_empty C (branch_empty Q ok C mem)
  have old : ProducerLeAt rowLe 0 S D := (C681.ArgumentProjection.meet_at _ _ _).mpr domains
  let n : E := ⟨fun _ => cover D,fun _ => []⟩
  have h := (C681.ArgumentProjection.meet_at _ _ _).mp (escapes D dok old)
  have qSeen : ProbeAt rowLe 1 n Q (.arrowArgument 0) :=
    (probe_exact Q 0 n 0).mpr ⟨C,mem,h⟩
  have impossible := (producerLeAt_iff_probe _ _ _).mp kLess n (.arrowArgument 0) qSeen
  exact cover_shape D 0 n (impossible n (.arrowResult .trivial) trivial)

end Yulang.I143.C685.EmptyRows
