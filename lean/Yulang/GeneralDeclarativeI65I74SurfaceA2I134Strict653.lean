import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PreludeExact653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

/-- On a computed *typed* keeper wire, no admissible ordinary assignment
forces the effect row at a head to equal the row at the actual argument.
Adding the converse of the authored covariance edge rejects actual model
extensions, even with all other identities fixed. -/
theorem typed_covariance_strict (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) (w : DirectMixed)
    (run : runTypedPlain files q = some p) (emitted : p.original.wire = some w)
    (u : Fin 4 → RegularVal635) (regular : LeftValueMeaning u)
    (extra : String) (notSeed : ¬ p.original.scope.input.argument.body.seed extra) :
    ∃ rows, (solveWrittenInputs w.firstEdges).Models (fun _ _ => True) u ∧
      rows (.seed p.original.scope.input.argument.callbackSite) = p.original.scope.input.argument.body.seed ∧
      GlobalModel w.downstreamRows rows ∧
      rows (.argument p.original.scope.input.argument.argumentSite) = p.original.scope.input.argument.body.seed ∧
      ∀ h ∈ p.original.scope.input.loaded,
        ¬ GlobalModel ((.head h.headerSite,.argument p.original.scope.input.argument.argumentSite)::
          w.downstreamRows) rows := by
  obtain ⟨orig,_,_,_⟩ := typed_plain_source _ _ _ run
  have direct := (direct_result_exact _ _ _).mpr orig
  obtain ⟨_,_,_,models⟩ := direct_result_models _ _ _ _ direct emitted
  let inp := p.original.scope.input
  let seed := inp.argument.body.seed
  let extension : HeadRead → RowSet := fun _ f => seed f ∨ f = extra
  have fit : FitsOriginalRows inp seed extension :=
    ⟨fun _ h => h,fun _ _ _ h => .inl h,fun _ _ _ _ _ => rfl⟩
  obtain ⟨rows,original,arg,headRows⟩ := (original_row_family_exact _ _ _).mp fit
  obtain ⟨vals,seedEq,graph⟩ := (models u rows).mp ⟨regular,original⟩
  refine ⟨rows,vals,seedEq,graph,arg,?_⟩
  intro h mem converse
  have new : rows (.head h.headerSite) extra := (headRows h mem).1.symm ▸ Or.inr rfl
  have impossible := converse (.head h.headerSite,.argument inp.argument.argumentSite)
    List.mem_cons_self extra new
  change rows (.argument inp.argument.argumentSite) extra at impossible
  rw [arg] at impossible
  exact notSeed impossible

def identityOnly (a : ArgumentRead) (h : HeadRead) : List (RowKey × RowKey) :=
  commonFlows a ++ [(.head h.headerSite,.binder h.binderSite),(.binder h.binderSite,.head h.headerSite)]

/-- For a one-real-head input, dropping the covariant comparison enlarges
the precise set of original models whenever the callback has a real
required operation. Nothing changes in the seed or the two identities. -/
theorem dropping_covariance_changes_models (p : InputRead) (h : HeadRead)
    (sole : p.loaded = [h]) (needed : String) (nonempty : p.argument.body.seed needed) :
    ∃ rows, rows (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel (identityOnly p.argument h) rows ∧ ¬ GlobalModel (rosterFlows p) rows := by
  let r : GlobalRows := fun k =>
    match k with
    | .head _ | .binder _ => fun _ => False
    | _ => p.argument.body.seed
  refine ⟨r,rfl,?_,?_⟩
  · intro edge mem
    simp only [identityOnly,commonFlows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with ((rfl | rfl | rfl) | (rfl | rfl)) <;> exact fun _ h => h
  · intro full
    have mem : (.argument p.argument.argumentSite,.head h.headerSite) ∈ rosterFlows p := by
      simp [rosterFlows,sole,headFlows]
    exact full _ mem needed nonempty

/-- With physically different head and binder windows, extending one
original head leaves every other head unchanged. Even if their written
binder spellings agree, the row source does not collapse the heads. -/
theorem extend_single_head_only (p : InputRead) (winner : HeadRead) (actual upper : RowSet)
    (lower : subRow p.argument.body.seed actual) (inside : subRow actual upper)
    (separate : ∀ other ∈ p.loaded, other ≠ winner →
      other.headerSite ≠ winner.headerSite ∧ other.binderSite ≠ winner.binderSite) :
    ∃ rows, SourceRosterRows p rows ∧ rows (.argument p.argument.argumentSite) = actual ∧
      ∀ h ∈ p.loaded, rows (.head h.headerSite) = (if h = winner then upper else actual) ∧
        rows (.binder h.binderSite) = (if h = winner then upper else actual) := by
  let vals := fun h : HeadRead => if h = winner then upper else actual
  have allFit : ∀ h ∈ p.loaded, subRow actual (vals h) := by
    intro h _
    unfold vals
    split
    · exact inside
    · exact fun _ h => h
  have agree : CoherentHeadRows p vals := by
    intro h hm j jm same
    by_cases a : h = winner <;> by_cases b : j = winner
    · simp [vals,a,b]
    · subst h
      have out := separate j jm b
      exact False.elim (same.elim (out.1 ∘ Eq.symm) (out.2 ∘ Eq.symm))
    · subst j
      have out := separate h hm a
      exact False.elim (same.elim out.1 out.2)
    · simp [vals,a,b]
  exact (original_row_family_exact p actual vals).mp ⟨lower,allFit,agree⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
