import Fresh.EffectEchoTrace

/-! Commute the relay proof through an unrelated shallow handler.
    Its arm receives the actual, unmodified continuation. -/
namespace Fresh.Effect.Echo
open Interval
variable {n : Nat} {s : Cell} {z : Place n} {u v ρ} {ty : Nat → Named.Value}
  {r r' : Groups n} {α : Type} {P : α → Prop}

private theorem keep {k key : Key} {pat : Pattern} {p : Place n} {a}
    (mem : s.Reaches r z key a) (ne : origin p.zone k ≠ origin z.zone key) :
    s.Reaches (r.subtract p k pat) z key a := by
  obtain ⟨o,m,e,f⟩ := mem
  exact ⟨o,List.mem_filter.mpr ⟨m,decide_eq_true (.inl (by rw [e]; exact Ne.symm ne))⟩,e,f⟩

theorem trim {p : Place n} {key} {t : Trace n α}
    (w : origin p.zone key ≠ origin z.zone s.write)
    (d : origin p.zone key ≠ origin z.zone s.read)
    (h : s.Client r z u ty v ρ P (forward (origin p.zone key) t)) :
    s.Client (r.subtract p key .total) z u ty v ρ P (forward (origin p.zone key) t) := by
  have free := absent (origin p.zone key) t
  generalize forward (origin p.zone key) t = x at h free ⊢
  induction h with
  | ret ok => exact .ret ok
  | write m l _ ih => exact .write (keep m w) l (ih (free.2 _))
  | read m _ ih => exact .read (keep m d) (fun i l => ih i l (free.2 _))
  | other m a b _ ih =>
    exact .other ((Groups.subtract_exact ..).mpr ⟨m,.inl free.1⟩) a b (fun i => ih i (free.2 i))

theorem handle {t : Trace n α} {target : Option (Mark n)}
    (h : s.Client r z u ty v ρ P (relay target t))
    (p : Place n) (key : Key) (pat : Pattern)
    (w : origin p.zone key ≠ origin z.zone s.write)
    (d : origin p.zone key ≠ origin z.zone s.read)
    (other : some (origin p.zone key) ≠ target)
    {Q : α → Prop} (sub : ∀ x, P x → Q x)
    (arm : Nat → (Nat → Trace n α) → Trace n α)
    (ok : ∀ x k, (∀ y, s.Client r z u ty v ρ P (relay target (k y))) →
      s.Client r' z u ty v ρ Q (relay target (arm x k))) :
    s.Client ((r.subtract p key pat).merge r') z u ty v ρ Q
      (relay target (t.handle (origin p.zone key) pat.matchesPayload .ret arm)) := by
  have extend {key' a} (m : s.Reaches r z key' a) (ne : origin p.zone key ≠ origin z.zone key') :
      s.Reaches ((r.subtract p key pat).merge r') z key' a := by
    obtain ⟨o,m',rest⟩ := keep (pat := pat) m ne
    exact ⟨o,List.mem_append_left _ m',rest⟩
  induction t with
  | ret x =>
    rw [done] at h
    rw [Trace.handle,done]
    cases h with | ret valid => exact .ret (sub _ valid)
  | ask o i k ih =>
    rw [Trace.handle]
    by_cases eq : some o = target
    · have ne : o ≠ origin p.zone key := fun e => other (e ▸ eq)
      rw [ite_eq_right (fun m => ne m.1),hit eq]
      rw [hit eq] at h
      exact ih i h
    rw [miss eq] at h
    cases h with
    | write m le _ =>
      rw [ite_eq_right (fun q => w q.1.symm),miss eq]
      exact .write (extend m w) le (ih _ (by assumption))
    | read m next =>
      rw [ite_eq_right (fun q => d q.1.symm),miss eq]
      exact .read (extend m d) (fun y l => ih y (next y l))
    | other m a b next =>
      split
      · exact (ok i k next).right _
      · rename_i skip
        rw [miss eq]
        refine .other ((Groups.merge_exact ..).mpr (.inl ((Groups.subtract_exact ..).mpr
          ⟨m,?_⟩))) a b (fun y => ih y (next y))
        cases pat with
        | total => exact .inl fun e => skip ⟨e,rfl⟩
        | partialArm => exact .inr rfl

end Fresh.Effect.Echo
