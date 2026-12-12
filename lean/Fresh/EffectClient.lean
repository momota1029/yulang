import Fresh.EffectStateSafety

/-! Composition of typed clients. Each use of a captured continuation
    keeps its own premise about replies, even after row weakening. -/
namespace Fresh.Effect
open Interval
variable {n : Nat} {s : Cell} {z : Place n} {u v ρ} {ty : Nat → Named.Value}
  {r r' : Groups n} {α β : Type} {P : α → Prop}

namespace Cell.Client

theorem mono {Q : α → Prop} {t : Trace n α} (h : s.Client r z u ty v ρ P t)
    (more : ∀ o, r.Has o → r'.Has o)
    (add : ∀ k a, s.Reaches r z k a → s.Reaches r' z k a)
    (sub : ∀ x, P x → Q x) : s.Client r' z u ty v ρ Q t := by
  induction h with
  | ret ok => exact .ret (sub _ ok)
  | write mem le _ ih => exact .write (add _ _ mem) le ih
  | read mem _ ih => exact .read (add _ _ mem) ih
  | other mem w d _ ih => exact .other (more _ mem) w d ih

theorem left {t : Trace n α} (h : s.Client r z u ty v ρ P t) (q : Groups n) :
    s.Client (r.merge q) z u ty v ρ P t := by
  apply h.mono (fun _ m => (Groups.merge_exact ..).mpr (.inl m)) _ (fun _ => id)
  rintro _ _ ⟨o,m,rest⟩
  exact ⟨o,List.mem_append_left _ m,rest⟩

theorem right {t : Trace n α} (h : s.Client r z u ty v ρ P t) (q : Groups n) :
    s.Client (q.merge r) z u ty v ρ P t := by
  apply h.mono (fun _ m => (Groups.merge_exact ..).mpr (.inr m)) _ (fun _ => id)
  rintro _ _ ⟨o,m,rest⟩
  exact ⟨o,List.mem_append_right _ m,rest⟩

theorem bind {Q : β → Prop} {t : Trace n α} {f : α → Trace n β}
    (h : s.Client r z u ty v ρ P t) (next : ∀ x, P x → s.Client r' z u ty v ρ Q (f x)) :
    s.Client (r.merge r') z u ty v ρ Q (t.bind f) := by
  have both := h.left r'
  clear h
  induction both with
  | ret ok => exact (next _ ok).right r
  | write mem le _ ih => exact .write mem le ih
  | read mem _ ih => exact .read mem ih
  | other mem w d _ ih => exact .other mem w d ih

private theorem retained {k key : Key} {pat : Pattern} {p : Place n} {a}
    (mem : s.Reaches r z key a) (ne : origin p.zone k ≠ origin z.zone key) :
    s.Reaches (r.subtract p k pat) z key a := by
  obtain ⟨o,m,e,f⟩ := mem
  exact ⟨o,List.mem_filter.mpr ⟨m,decide_eq_true (.inl (by rw [e]; exact Ne.symm ne))⟩,e,f⟩

/-- Non-state operations are open. An arm may call the unwrapped
    continuation any number of times and with arbitrary tokens. -/
theorem handle {t : Trace n α} (h : s.Client r z u ty v ρ P t)
    (p : Place n) (key : Key) (pat : Pattern)
    (w : origin p.zone key ≠ origin z.zone s.write)
    (d : origin p.zone key ≠ origin z.zone s.read)
    {Q : α → Prop} (sub : ∀ x, P x → Q x)
    (arm : Nat → (Nat → Trace n α) → Trace n α)
    (ok : ∀ x k, (∀ y, s.Client r z u ty v ρ P (k y)) →
      s.Client r' z u ty v ρ Q (arm x k)) :
    s.Client ((r.subtract p key pat).merge r') z u ty v ρ Q
      (t.handle (origin p.zone key) pat.matchesPayload .ret arm) := by
  have extend {key' a} (m : s.Reaches r z key' a) (ne : origin p.zone key ≠ origin z.zone key') :
      s.Reaches ((r.subtract p key pat).merge r') z key' a := by
    obtain ⟨o,m',rest⟩ := retained (pat := pat) m ne
    exact ⟨o,List.mem_append_left _ m',rest⟩
  induction h with
  | ret valid => exact .ret (sub _ valid)
  | write m le _ ih =>
    rw [Trace.handle,ite_eq_right (fun hit => w hit.1.symm)]
    exact .write (extend m w) le ih
  | read m _ ih =>
    rw [Trace.handle,ite_eq_right (fun hit => d hit.1.symm)]
    exact .read (extend m d) ih
  | other m a b next ih =>
    rw [Trace.handle]
    split
    · exact (ok _ _ next).right _
    · rename_i miss
      refine .other ((Groups.merge_exact ..).mpr (.inl ((Groups.subtract_exact ..).mpr
        ⟨m,?_⟩))) a b ih
      cases pat with
      | total => exact .inl fun e => miss ⟨e,rfl⟩
      | partialArm => exact .inr rfl

end Cell.Client
end Fresh.Effect
