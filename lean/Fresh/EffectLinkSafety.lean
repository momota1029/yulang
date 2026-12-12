import Fresh.EffectLinkFrozen
import Fresh.EffectLinkPruneBlock

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Yulang Fresh.Interval

open Joint Defaults
variable (e : Block) {r : Result e.size} {ρ : Named.Env} {impl : Nat → Value → Outcome Value}

/-- Conditional only at the external interface. In particular the
    implementation does not have to work at all possible captures. -/
theorem safe (h : r ∈ e.infer) (off : r.Offers ρ) (ok : e.Respects ρ impl) :
    Bounded r.report.ops (Post r.report.Supports) (e.run impl) := by
  have one := e.run_typed (e.sound h off (fun _ : Unit => .bottom) (fun _ => .bottom)) ok
  rw [((e.inferred _).mp h).2.2.2.2]
  refine ⟨safe_paths one.safe ?_,one.order⟩
  intro ops v path
  cases v with
  | none => trivial
  | some ret =>
    obtain ⟨_,_,mem⟩ := path.post one.safe
    exact ⟨mem.arity_eq,fun params param =>
      path.post (e.run_typed (e.sound h off params param) ok).safe⟩

theorem handled (h : r ∈ e.infer) (off : r.Offers ρ) (ok : e.Respects ρ impl) (hs : List Joint.Arm) :
    Bounded (Joint.residual r.report.ops hs) (Post r.report.Supports) (handleAll (e.run impl) hs) :=
  (e.safe h off ok).stack hs

def check (cs : List Catcher) (out : Permission) :=
  if permits cs && conforms e.body.ops cs out then
    e.pruned.map fun r => {r with report := {r.report with ops := rest e.body.ops cs}}
  else []

theorem checked (cs out r) :
    r ∈ e.check cs out ↔ Authorized cs ∧
      (∀ p ∈ parents (rest e.body.ops cs), out.admits p = true) ∧
      ∃ a ∈ e.infer, r = {a with report := {a.report with ops := rest e.body.ops cs}} := by
  rw [check,e.pruned_eq,← permits_exact,← conforms_exact,← and_assoc,← Bool.and_eq_true]
  split <;> simp_all only [true_and,List.mem_map,eq_comm,List.not_mem_nil,false_and]

theorem accepted (cs out) :
    (∃ r, r ∈ e.check cs out) ↔ e.HasSolution ∧ Authorized cs ∧
      ∀ p ∈ parents (rest e.body.ops cs), out.admits p = true := by
  rw [← e.feasible]
  constructor
  · rintro ⟨r,mem⟩
    obtain ⟨auth,allow,a,h,_⟩ := (e.checked ..).mp mem
    exact ⟨⟨a,h⟩,auth,allow⟩
  · rintro ⟨⟨a,h⟩,auth,allow⟩
    exact ⟨_,(e.checked ..).mpr ⟨auth,allow,a,h,rfl⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
