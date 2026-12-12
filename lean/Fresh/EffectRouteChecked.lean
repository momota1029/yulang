import Fresh.EffectRouteSafety
import Fresh.EffectArmEffect

/-! Escape checks on the actual Source bodies associated with the
    handlers, independently of which callers are already known. -/
namespace Fresh.Effect.Route
open ArmScope Interval

structure Handler where
  captures : List Shape
  result : Shape
  signature : ArmScope.Signature captures result
  setting : signature.Setting
  body : Source signature.bindings result

namespace Handler

def check (a : Handler) (v : Center.Declarations) :=
  a.signature.inspect a.setting a.body v

def Valid (a : Handler) (v) :=
  ∃ p, a.body.analyze = some p ∧ a.signature.Valid a.setting p v

theorem check_exact (a : Handler) (v) : a.check v = true ↔ a.Valid v :=
  a.signature.inspect_exact a.setting a.body v

end Handler

namespace Flow
variable {h : Nat} {Γ : List Shape} {a : Shape} {E : Language}

def checkBodies (x : Flow h Handler E Γ a) (s : Stack h Handler) (v) :=
  if (s ++ x.arms).all (fun f => f.arm.check v) then some (x.route s) else none

theorem bodies_exact (x : Flow h Handler E Γ a) (s v d) :
    x.checkBodies s v = some d ↔
      (∀ f ∈ s ++ x.arms, f.arm.Valid v) ∧ d = x.route s := by
  unfold checkBodies
  have eq : (s ++ x.arms).all (fun f => f.arm.check v) = true ↔
      ∀ f ∈ s ++ x.arms, f.arm.Valid v := by simp only [List.all_eq_true,Handler.check_exact]
  rw [← eq]
  cases (s ++ x.arms).all (fun f => f.arm.check v) <;> simp [eq_comm]

theorem captured_body {x : Flow h Handler E Γ a} {s v d}
    (ok : x.checkBodies s v = some d) {o f} (hit : (o,f) ∈ d.assigned) :
    o = f.target ∧ f.arm.Valid v := by
  obtain ⟨all,rfl⟩ := (x.bodies_exact ..).mp ok
  obtain ⟨eq,mem⟩ := x.origin_of s hit
  exact ⟨eq,all _ (List.mem_append.mpr mem)⟩

theorem extend_bodies {x : Flow h Handler E Γ a} {s v d}
    (ok : x.checkBodies s v = some d) (t)
    (outer : ∀ f ∈ t, f.arm.Valid v) :
    x.checkBodies (s ++ t) v = some (d.fill t) := by
  obtain ⟨all,rfl⟩ := (x.bodies_exact ..).mp ok
  rw [bodies_exact,incremental]
  simp only [List.forall_mem_append] at all ⊢
  exact ⟨⟨⟨all.1,outer⟩,all.2⟩,trivial⟩

end Flow
end Fresh.Effect.Route
