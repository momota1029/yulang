import Fresh.EffectShallowCheck

/-! End-to-end guarantees for a matched call. The result theorem runs
    the original three programs with the actual payload and resumption. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)

theorem analyze_app {Γ u a} (f : Source Γ (.plain u a)) (x : Source Γ u) :
    (Source.app f x : Source Γ a).analyze = do
      let g ← f.analyze
      let y ← x.analyze
      return .pipe y g := by
  rw [Source.analyze]
  cases f.analyze <;> cases x.analyze <;> first | rfl | simp [Program.apply?]

namespace Invocation
variable {x : Invocation} {i : Inputs} {o : Outer} {v : Center.Declarations}
  {ans : Answer .atom}

theorem program {j : Job .atom} (analyzed : (x.term i).analyze = some j.program) :
    (j.runTypes symbolic).2 = [x.answer] := by
  suffices ∀ (p : Program [] .atom), (x.term i).analyze = some p →
      ∀ w : World p.core.sites, (p.check symbolic w id (home _) Context.empty).2 = [x.answer] from
    this _ analyzed j.world
  intro p ok
  rw [term,source,analyze_app,analyze_app,constrain] at ok
  dsimp only at ok
  rw [Source.analyze,Source.analyze,Source.analyze,require,analyze_app] at ok
  cases h : x.call.body.analyze <;> rw [h] at ok <;> try contradiction
  generalize ht : x.call.make.analyze = m at ok
  cases m <;> try contradiction
  generalize hk : (gate (.var (x.localId i)) (.fn .wildcard (require x.resumed x.call.rest))).analyze = k at ok
  cases k <;> try contradiction
  cases ok
  intro w
  rfl

theorem outer_answer {cfg} (outer : o.infer (x.term i) cfg v = some ans) :
    ans.result = [x.answer] := by
  suffices ∃ j : Job .atom, (x.term i).analyze = some j.program ∧ j.infer v = some ans by
    obtain ⟨j,low,solved⟩ := this
    obtain ⟨_,_,_,_,rfl⟩ := (j.infer_some ..).mp solved
    exact program low
  cases o with
  | state =>
    obtain ⟨j,m,solved⟩ := Option.bind_eq_some_iff.mp outer
    exact ⟨j,((Source.job_exact ..).mp m).1,solved⟩
  | echo key arm =>
    obtain ⟨_,j,desc,_,solved⟩ := (Source.echo_found ..).mp outer
    exact ⟨j.listen key,desc.1,solved⟩

theorem answer_type (ok : x.infer i o v = some ans) : ans.result = [x.answer] :=
  outer_answer ((x.found ..).mp ok).2

theorem center_fresh (ok : x.infer i o v = some ans) : x.localId i < ans.center := by
  obtain ⟨job,inputs,m⟩ := Outer.job ((x.found ..).mp ok).2
  obtain ⟨q,_,prep,_,rfl⟩ := (job.infer_some ..).mp m
  unfold Job.prepare at prep
  split at prep
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp prep
    apply StateProblem.fresh
    simp [StateProblem.names,Job.make,Cell.initialized,Cell.problem,inputs,config]
  · contradiction

theorem outer_result {cfg : Inputs} (ok : o.infer (x.term i) cfg v = some ans) :
    ∃ (p : Binary) (c : Cell), build x.call = some p ∧ cfg.loop.infer = some c ∧
      ∀ ρ, Center.Admits v ans.table ρ → ∀ encode,
        (cfg.loop.run (home _) cfg.unit (o.relay encode (run p id root Env.empty)) cfg.initial).Fits
          (c.remaining (o.rest (plan (decorated p)).rows) (home _)).Has
          (fun z => Center.Le v (token cfg.kind cfg.unit z.1) (Named.eval ρ x.answer) ∧
            Center.Le v (token cfg.kind cfg.unit z.2) (ρ ans.center)) := by
  obtain ⟨q,c,low,loop,out⟩ := Outer.result ok
  obtain ⟨p,built,rfl⟩ := Option.map_eq_some_iff.mp
    ((erased_result x.call (.var (x.localId i)) x.resumed x.answer).symm.trans low)
  refine ⟨p,c,built,loop,?_⟩
  unfold Outer.Outputs at out
  rw [actual,outer_answer ok] at out
  simp only [possibilities,List.mem_singleton,exists_eq_left] at out
  exact out

theorem result (ok : x.infer i o v = some ans) :
    x.Valid i o v ∧ ∃ (p : Binary) (c : Cell), build x.call = some p ∧ i.loop.infer = some c ∧
      ∀ ρ, Center.Admits v ans.table ρ → ∀ encode,
        (i.loop.run (home _) i.unit (o.relay encode (run p id root Env.empty)) i.initial).Fits
          (c.remaining (o.rest (plan (decorated p)).rows) (home _)).Has
          (fun z => Center.Le v (token i.kind i.unit z.1) (Named.eval ρ x.answer) ∧
            Center.Le v (token i.kind i.unit z.2) (ρ ans.center)) := by
  obtain ⟨valid,typed⟩ := (x.found ..).mp ok
  have out := outer_result typed
  exact ⟨valid,out⟩

end Invocation
end Fresh.Effect.Shallow
