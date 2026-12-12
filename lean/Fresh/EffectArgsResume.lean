import Fresh.EffectArgsEquiv

namespace Fresh.Effect.Branch.Regular.Nested.Args.Site
variable {n k : Nat} (c : Site n k)

/-- Only a suspended call needs another pass. Reuse the original
    expression, including all named arguments and their order. -/
def retry (tail : Tail k) : Stage (Answer n k) :=
  match c.body.infer with
  | none => .fail
  | some a => (c.learn a tail).infer

theorem learned (a tail) {i} (h : Supplies c.params c.view c.call i) :
    Supplies c.params (c.learn a tail).view c.call i := by
  have known {x d} (e : c.view x = .record d) : (c.learn a tail).view x = .record d := by
    simp [learn,e]
  generalize eq : c.call = call at h ⊢
  cases h with
  | explicit e => exact .explicit (known e)
  | direct e => exact .direct (known e)
  | named h => exact .named h
  | insert e ok => exact .insert (by simp [learn,e]) ok

theorem unchanged (a tail) {i} (h : prepare c.params c.view c.call = .ready i) :
    (c.learn a tail).infer = c.infer := by
  have eq := (prepare_exact ..).mpr (c.learned a tail ((prepare_exact ..).mp h))
  have b : (c.learn a tail).compile = c.compile := by
    change (prepare c.params (c.learn a tail).view c.call).bind _ = _
    rw [eq,compile,h]
    rfl
  simp only [infer,b]

theorem retry_exact (tail : Tail k) {a} (solved : c.body.infer = some a) :
    (∃ ans, c.retry tail = .ready ans) ↔ (c.learn a tail).HasSolution := by
  rw [retry,solved]
  exact (c.learn a tail).feasible

theorem retry_principal (tail : Tail k) {a} (solved : c.body.infer = some a)
    {S : Type} (tg : Graph n S) (target : Layer n S) :
    (∃ ans, c.retry tail = .ready ans ∧ ans.types.Instance Structural.rowLe tg target) ↔
      (c.learn a tail).Instance tg target := by
  rw [retry,solved]
  exact (c.learn a tail).principal tg target

end Fresh.Effect.Branch.Regular.Nested.Args.Site
