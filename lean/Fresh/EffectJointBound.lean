import Fresh.EffectJointTrace

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults
variable {k : Nat} {le : Order k}

theorem field_sub {r : Store} {d : Form} {t : Shape (Ref k)} (same : Same d t)
    (rel : Related le t r) (p : Defaults.Field) :
    (p.trace r).Sublist (p.effects d) := by
  cases e : r p.label with
  | some => rw [Defaults.Field.trace,e]; exact List.nil_sublist _
  | none =>
    obtain ⟨s,has,valid⟩ := rel
    have hit := valid p.label
    rw [e] at hit
    have missing : s p.label = none := by
      cases hs : s p.label with
      | none => rfl
      | some => rw [hs] at hit; cases hit
    have possible := (same p.label).mpr ((Shape.exact ..).mpr ⟨s,has,missing⟩)
    have test : (d.choices p.label).any Option.isNone = true :=
      List.any_eq_true.mpr ⟨none,possible,rfl⟩
    cases fb : p.fallback <;> simp [Defaults.Field.trace,Defaults.Field.effects,e,fb,test]

theorem trace_sub {r : Store} {d : Form} {t : Shape (Ref k)} (same : Same d t)
    (rel : Related le t r) (ps : List Defaults.Field) :
    (traceFor r ps).Sublist (effectsFor d ps) := by
  induction ps with
  | nil => exact .slnil
  | cons p ps ih => exact (field_sub same rel p).append ih

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
