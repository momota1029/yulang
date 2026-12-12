import Fresh.EscapeMachine
import Fresh.LogicTotal

/-! Observation includes the entire remainder after each possible
    reply. A returned closure has to work at every invocation. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

def Shows (m : Image n) (q : Seg.Config n) (e : Event n) :=
  (∃ d, m.observe q d = some e) ∧
    ∀ d e', m.observe q d = some e' → e' = e

inductive Tracks (m : Image n) : Seg.Config n → Creation n → Prop where
  | stuck {q} : Shows m q .stuck → Tracks m q (.ret none)
  | ready {q c f} : Shows m q (.ready c) → c.Implements f → Tracks m q (.ret (some f))
  | request {q o x r k} : Shows m q (.request o x r) →
    (∀ i, Tracks m (Seg.resume {} r i) (k i)) → Tracks m q (.ask o x k)

theorem shows (m : Image n) {q d c} (hit : Seg.run d q = some c) :
    Shows m q (m.dispatch c) := by
  refine ⟨⟨d,by rw [Image.observe,hit]; rfl⟩,?_⟩
  intro i e eq
  obtain ⟨c',h,rfl⟩ := Option.map_eq_some_iff.mp eq
  have same := (Logic.run_more h (Nat.le_max_left i d)).symm.trans (Logic.run_more hit (Nat.le_max_right i d))
  exact congrArg _ (Option.some.inj same)

theorem replay (p : Source n) {t q} (ok : Seg.Models q t) :
    Tracks p.emit q (p.handle t) := by
  induction t generalizing q with
  | ret v =>
    obtain ⟨d,c,hit,h⟩ := ok.finite
    cases h
    cases v with
    | none => exact .stuck (shows p.emit hit)
    | some v =>
      refine .ready (shows p.emit hit) (converted p.normal ?_)
      rw [Seg.put_eq]
      exact (empty n).put v
  | ask o x k ih =>
    obtain ⟨d,c,hit,h⟩ := ok.finite
    cases h with
    | @request _ _ r _ next =>
      have obs := shows p.emit hit
      simp only [Image.dispatch,Source.emit,lookup] at obs
      rw [Source.handle]
      cases eq : p.rules.find? (·.accepts o x) with
      | none =>
        rw [eq] at obs
        exact .request obs (fun i => ih i (next i))
      | some a =>
        rw [eq] at obs
        refine .ready obs (converted a.body ?_)
        rw [Seg.put_eq]
        exact (captured next).put _

theorem compiled {p : Source n} {d out m} (ok : p.compile d = some (out,m)) :
    out.Safe d p.run ∧ Tracks m (Seg.start m.action) p.run := by
  refine ⟨safe ((complete ..).mp ⟨_,ok⟩),?_⟩
  simp only [Source.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,e⟩ := ok
  cases e
  apply replay
  exact simulation p.action

end Fresh.Effect.Branch.Escape
