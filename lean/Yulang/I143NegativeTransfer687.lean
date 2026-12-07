import Yulang.I143NegativeTemplate687

namespace Yulang.I143.C687.NegativeTransfer
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq arg_of_bottom)
open C684.UniversalEnvelope (Bound)
open IndependentResult (write write_self)
open NegativeTemplate (Shape fill terminal same slotView slot_read view_exact)

def rootTag : O → List Nat
  | .variant k _ => [k]
  | _ => []

theorem fresh_no_root (d r : Nat) (e : E) (o : O) (k m : Nat) (known : terminal o = some k)
    (off : m ∉ rootTag o) :
    ¬ ProbeAt rowLe r e (Common.observeTy d (.variant m (.node .top) : Ty)) o := by
  rw [probe_eq]
  cases o <;> try contradiction
  case variant l inside =>
    intro h
    exact off (List.mem_singleton.mpr h.1)
  all_goals
    cases d <;> exact id

theorem variant_same (d0 : T) (e : E) (r : Nat) (o : O) (k m : Nat)
    (known : terminal o = some k) (val : e.types k = d0) (off : m ∉ tags d0) :
    same (.variant m (.node .top)) .bottom e r o := by
  intro j ask d
  obtain rfl : j = k := Option.some.inj (ask.symm.trans known)
  cases d with
  | zero => rfl
  | succ d =>
    change atStep r (e.types j) (Common.observeTy d (.variant m (.node .top))) ↔
      atStep r (e.types j) (Common.observeTy d (.bottom : Ty))
    have eq : Common.observeTy d (.bottom : Ty) = .bottom := by cases d <;> rfl
    rw [eq,val]
    exact ⟨RepeatedSpine.selected_fresh d0 e d r m off,fun h => arg_of_bottom _ _ _ h⟩

def mixed (s : Shape) (A : Ty) : Ty := .inter A (fill A s)

theorem transfer (s : Shape) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (mixed s A)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (fill .bottom s)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o force
  cases ask : terminal o with
  | none =>
    have t := (producerLeAt_iff_probe _ _ _).mp (all .top) e o force
    change ProbeAt rowLe r e (.inter (Common.observeTy d (.top : Ty))
      (Common.observeTy d (fill .top s))) o at t
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp t with extra | inside
    · rw [probe_eq] at extra
      cases d <;> cases o <;> first | contradiction | exact CommonFinite.probeAt_trivial _ _
    · rw [view_exact,probe_eq] at inside ⊢
      exact (slot_read s .top .bottom e r d [] o (fun n h => by rw [ask] at h; contradiction)).mp inside
  | some k =>
    let D := e.types k
    let used := tags D ++ rootTag o
    let fresh := next used
    let A : Ty := .variant fresh (.node .top)
    have safe := next_fresh used
    have h := (producerLeAt_iff_probe _ _ _).mp (all A) e o force
    change ProbeAt rowLe r e (.inter (Common.observeTy d A) (Common.observeTy d (fill A s))) o at h
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp h with direct | body
    · exact False.elim (fresh_no_root d r e o k fresh ask (fun m => safe (List.mem_append_right _ m)) direct)
    · rw [view_exact,probe_eq] at body ⊢
      exact (slot_read s A .bottom e r d [] o (variant_same D e r o k fresh ask rfl
        (fun m => safe (List.mem_append_left _ m)))).mp body

theorem bound_known (s : Shape) (A : Ty) : Subtype (mixed s A) (fill .bottom s) := by
  have project := ((Common.common_inter_is_meet A (fill A s) (mixed s A)).mp (Common.subtype_refl _)).2
  exact Common.subtype_trans project (NegativeTemplate.antitone s A .bottom
    (CommonEffectTypeNormalisation.bottom_subtype _))

theorem exact (s : Shape) (d r : Nat) (Q : T) :
    (∀ A, ProducerLeAt rowLe r (Common.observeTy d (mixed s A)) Q) ↔
      ProducerLeAt rowLe r (Common.observeTy d (fill .bottom s)) Q := by
  refine ⟨transfer s d r Q,?_⟩
  intro cmp A
  exact (producerLeAt_iff_probe _ _ _).mpr (fun e o p =>
    (producerLeAt_iff_probe _ _ _).mp (bound_known s A d r) e o
      ((producerLeAt_iff_probe _ _ _).mp cmp e o p))

variable {ι : Type}

theorem write_current [DecidableEq ι] (e : ι → Ty) (j : ι) :
    write e j (e j) = e := by
  funext k
  by_cases h : k = j
  · subst k
    exact write_self e j (e j)
  · exact IndependentResult.write_away e j k h (e j)

def envelope [DecidableEq ι] (j : ι) (R : (ι → Ty) → Ty) (S : (ι → Ty) → Shape)
    (B : Bound ι) (reflected : ∀ e A, R (write e j A) = fill A (S e))
    (reduces : ∀ e, B.value e = fill .bottom (S e)) : Bound ι where
  value e := .inter (e j) (R e)
  lower := .bottom
  upper := B.upper
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    have pr := reflected e (e j)
    rw [write_current] at pr
    rw [pr]
    exact Common.subtype_trans (bound_known (S e) (e j)) (by rw [← reduces]; exact (B.brackets e).2)
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro q o _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) q o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply (B.transfer d r Q).2
      intro e
      rw [reduces]
      apply transfer (S e) d r Q
      intro A
      have p := all (write e j A)
      rwa [write_self,reflected e A] at p

end Yulang.I143.C687.NegativeTransfer
