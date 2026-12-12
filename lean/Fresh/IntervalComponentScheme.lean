import Fresh.IntervalComponentTyping

/-!
One normalized interval table describes the entire component.
Each exported signature projects a different result from that table.
Captures refer to outer centers only, never to hidden witnesses of calls.
-/
namespace Fresh.Interval.Scc
open Named (Value Term eval)
open LetPoly (Formula Offers outer inner weave push)

/-- A component center i already occurs as outer i in p. Capture
    those indices and map environment slot outer i back to i. The
    other positions of the pullback are not read by the signature. -/
def project (captured : List Nat) (ty : Term) (p : Formula) :=
  (LetPoly.signature (captured.map outer) (LetPoly.rename outer ty) p.clauses).pull
    (push 0 (weave Nat.succ Nat.succ))

theorem project_exact (captured ty p d ρ t) :
    Offers (project captured ty p) d ρ t ↔ ∃ σ : Named.Env,
      (∀ i ∈ captured, σ i = ρ i) ∧ p.Sat d σ ∧ t = eval σ ty := by
  have env : push t ρ ∘ push 0 (weave Nat.succ Nat.succ) = push t (weave ρ ρ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [Function.comp_apply,push,weave]
  unfold Offers project
  rw [Formula.pull_exact,env,← Offers,LetPoly.signature_exact]
  simp only [List.forall_mem_map,LetPoly.weave_outer,LetPoly.rename_exact]
  constructor
  · rintro ⟨τ,cap,sat,eq⟩
    exact ⟨τ ∘ outer,cap,⟨τ ∘ inner,by rw [LetPoly.unpack]; exact sat⟩,eq⟩
  · rintro ⟨σ,cap,⟨τ,sat⟩,eq⟩
    refine ⟨weave σ τ,by simpa using cap,sat,?_⟩
    rw [show weave σ τ ∘ outer = σ by funext i; simp]
    exact eq

def conjoin : List Formula → Formula
  | [] => .free []
  | p :: ps => p.both (conjoin ps)

theorem conjoin_exact (ps d ρ) :
    (conjoin ps).Sat d ρ ↔ ∀ p ∈ ps, p.Sat d ρ := by
  induction ps with
  | nil => simp [conjoin,Formula.free_exact,Center.Satisfies]
  | cons p ps ih => simp only [conjoin,Formula.both_exact,ih,List.forall_mem_cons]

/-- A demand uses a distinct instance and can widen the offered type. -/
def demand (scheme : Formula) (ty : Term) := LetPoly.atTerm (LetPoly.use scheme) ty id

theorem demand_exact (scheme ty d σ) :
    (demand scheme ty).Sat d σ ↔ ∃ t, Offers scheme d σ t ∧ Center.Le d t (eval σ ty) := by
  rw [demand,LetPoly.atTerm_exact,LetPoly.use_exact]
  rfl

end Fresh.Interval.Scc
