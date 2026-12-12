import Fresh.EffectLinkRecCalls

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
namespace Definitions
variable (ds : Definitions)

def eval (ds : Definitions) (plan : Scc.Plan) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | depth+1 => fun i v =>
    ((ds.body i).select v).bind (Action.run plan (ds.eval plan depth) i (ds.param i).ty v)

theorem preserves {plan} (resolved : Online.Resolves ds.group [] ds.group.dots plan)
    (depth : Nat) : Preserves (ds.group.program plan) (ds.eval plan depth) := by
  let p := ds.group.program plan
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _; trivial
  | succ depth ih =>
    intro root n σ checks i inside v arg
    rw [eval]
    have localTy := checks.1 i inside
    apply Outcome.Safe.bind (ds.selected arg localTy)
    rintro a ⟨arm,valid⟩
    cases a with
    | ret a =>
      have sub : Center.Le variance (Named.eval σ (a.term (ds.param i).ty)) (σ i) :=
        valid _ (.head _)
      exact (a.safe arg (fun _ h => valid _ (.tail _ h))).map fun _ mem => mem.up sub
    | call j a =>
      let c : Scc.Call := ⟨i,j,a.term (ds.param i).ty,.var i⟩
      have edge : c ∈ p.calls := by
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨⟨i,j,c.arg⟩,List.mem_flatMap.mpr ⟨i,inside.1,
          List.mem_flatMap.mpr ⟨.call j a,arm,.head _⟩⟩,rfl⟩
      exact Outcome.Safe.bind (a.safe arg valid) fun _ mem =>
        ih.call rfl checks edge inside mem
    | dot j key slot a =>
      let d := dotAt i j key slot (a.term (ds.param i).ty)
      have site : d ∈ ds.group.dots := List.mem_flatMap.mpr ⟨i,inside.1,
        List.mem_flatMap.mpr ⟨.dot j key slot a,arm,.head _⟩⟩
      obtain ⟨m,pick,hit⟩ := lookup_hit (resolved.sites.mem_iff.mpr site)
      have producer : Online.producer d ∈ p.calls :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(d,m),hit,.head _⟩)
      have provider : Online.provider (d,m) ∈ p.calls :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(d,m),hit,.tail _ (.head _)⟩)
      unfold d at pick
      rw [Action.run,pick]
      exact Outcome.Safe.bind (a.safe arg valid) fun _ mem =>
        Outcome.Safe.bind (ih.call rfl checks producer inside mem) fun _ receiver =>
          ih.call rfl checks provider inside receiver

end Definitions

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
