import Fresh.ScalarPrediction

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono Yulang

namespace Block
variable (e : Block) {x : Scc.Output}

def targets := e.body.firstPath.map Prod.fst

def prediction (x : Scc.Output) : Prediction :=
  e.body.predict (survey x .empty e.targets) .empty

theorem permits_prediction {r} (run : Scc.Online.infer e.group = some x)
    (mem : r ∈ e.infer) : (e.prediction x).Permits r.route := by
  obtain ⟨found,hit,⟨q,b,i⟩,w,_⟩ := (e.inferred _).mp mem
  have valid : available x r.route = true := by
    cases found.symm.trans run
    exact Option.isSome_iff_exists.mpr ⟨_,w⟩
  have model := q.sound i (fun _ : Unit => .bottom) (fun _ => .bottom)
  have combined : Poly.Models (e.lower r.route) _ _ _ ⟨q.focus,r.report.remaining⟩ :=
    ⟨q,b,rfl,model⟩
  simp only [lower,Poly.join_exact (n := space e.fns) (j := e.body.count) _ (unique _) _ _
    (fun _ h => declare_owned ((Poly.staged ..).mp h)) (fun _ => e.body.owns _ _ _ _ _),
    Poly.staged] at combined
  obtain ⟨l,left,decl,rest⟩ := combined
  have u : Unique (first (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.1
  have bare := ((declare_exact _ _ _ u ..).mp ⟨l,left,decl⟩).bare
  exact Uses.predict_safe hit rest (unique _).split.2 (proper bare)
    (fun _ h => offered_mem run valid h e.targets) (no_facts _)

theorem fixed_exact (run : Scc.Online.infer e.group = some x)
    {path} (fixed : e.prediction x = .fixed path) (r) :
    r ∈ e.infer ↔ e.attempt x path = some r := by
  constructor
  · intro h
    have ok := e.permits_prediction run h
    rw [fixed] at ok
    have eq : path = r.route := ok
    obtain ⟨found,_,⟨q,b,i⟩,w,ops⟩ := (e.inferred _).mp h
    cases found.symm.trans run
    rw [eq]
    exact (e.attempt_exact ..).mpr ⟨q,_,_,_,b,i,w,by rw [← ops]⟩
  · intro h
    rw [infer,run]
    exact List.mem_filterMap.mpr ⟨path,Uses.predicted fixed,h⟩

theorem impossible_empty (run : Scc.Online.infer e.group = some x)
    (no : e.prediction x = .impossible) : e.infer = [] := by
  cases eq : e.infer with
  | nil => rfl
  | cons r rest =>
    have ok := e.permits_prediction (r := r) run (by rw [eq]; exact .head _)
    rw [no] at ok
    contradiction

def decideRoute (x : Scc.Output) :=
  match e.prediction x with
  | .impossible => none
  | .fixed path => e.attempt x path
  | .ambiguous => e.body.search x (e.attempt x) []

def selectResult := (Scc.Online.infer e.group).bind e.decideRoute

theorem selectResult_eq : e.selectResult = e.firstResult := by
  rw [selectResult]
  cases run : Scc.Online.infer e.group with
  | none => rw [firstResult,run]; rfl
  | some x =>
    rw [Option.bind_some,decideRoute]
    split
    next no => rw [firstResult_eq,e.impossible_empty run no]; rfl
    next path h =>
      rw [firstResult_eq]
      cases v : e.infer.head? with
      | some r => exact (e.fixed_exact run h r).mp (List.mem_of_mem_head? v)
      | none =>
        cases hit : e.attempt x path with
        | none => rfl
        | some r =>
          have mem := (e.fixed_exact run h r).mpr hit
          rw [List.head?_eq_none_iff.mp v] at mem
          contradiction
    · rw [firstResult,run]

end Block

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
