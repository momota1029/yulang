import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Strict653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

/-- Renumbering recursion-node evidence does not change a capture's name,
path, input position or source bytes. -/
def renumberCapture (n : Nat) (c : Captured) : Captured :=
  {c with shape := renumberReceiver n c.shape}

theorem captured_renumbered (p : Pat) (v : Shape) (n i : Nat) (s : Site) (path : List Nat) :
    captured p (renumberReceiver n v) i s path =
      (captured p v i s path).map (renumberCapture n) := by
  induction p generalizing v path with
  | var => rfl
  | nominal => cases v <;> rfl
  | list p ih => cases v <;> simp [captured,renumberReceiver,ih]
  | record l p ih =>
    cases v <;> simp [captured,renumberReceiver]
    rename_i m x
    by_cases eq : l = m
    · subst m
      simpa [captured] using ih x (path ++ [0])
    · simp [eq]

theorem original_where_number_inert (h : HeadRead) (v : Shape) (n : Nat) (ws : List WhereAt) :
    seenWhereCycle h (renumberReceiver n v) ws = seenWhereCycle h v ws := by
  have fit : firstMatch (renumberReceiver n v) h = firstMatch v h := by
    unfold firstMatch
    rw [visit_renumbered]
    cases visit h.head.first v <;> rfl
  have direct (v : Shape) : hasDirectCycle (renumberReceiver n v) = hasDirectCycle v := by
    cases v <;> rfl
  simp only [seenWhereCycle,fit,capForWhere,captured_renumbered]
  have one (a : Pat) :
      (match a with
        | .var name => ((captured h.head.first v 0 ⟨h.headerSite.lo,h.headerSite.hi⟩ []).map
             (renumberCapture n)).any (fun c => c.name == name && hasDirectCycle c.shape)
        | _ => false) =
      (match a with
        | .var name => (captured h.head.first v 0 ⟨h.headerSite.lo,h.headerSite.hi⟩ []).any
             (fun c => c.name == name && hasDirectCycle c.shape)
        | _ => false) := by
    cases a <;> simp [List.any_map,Function.comp_def,renumberCapture,direct]
  apply congrArg (fun k : Bool => firstMatch v h && k)
  apply List.any_congr rfl
  intro w
  exact List.any_congr rfl one

/-- The complete local where-election decision is independent of the
internal node label assigned to a genuine original recursive occurrence.
In particular this transport preserves the priority of an original
value where-input over otherwise ambiguous candidates. -/
theorem original_where_election_number_inert (v : Shape) (n : Nat)
    (rows : List (HeadRead × List WhereAt)) :
    whereElection (renumberReceiver n v) rows = whereElection v rows := by
  have seen : (rows.any (fun p => seenWhereCycle p.1 (renumberReceiver n v) p.2)) =
      (rows.any (fun p => seenWhereCycle p.1 v p.2)) :=
    List.any_congr rfl (fun p => original_where_number_inert p.1 v n p.2)
  unfold whereElection
  rw [seen,plain_election_renumbered]

/-- On a recovered original producer, the elected where-K2 predicate
can use its graph identifier instead of the authored ordinal. The
roster argument here is still separate; this is not a theorem of full
original where/dictionary availability. -/
theorem where_election_at_typed_receiver (files : List OriginalFile) (q : OriginalOccurrence)
    (p : TypedPlainPacket) (run : runTypedPlain files q = some p)
    (rows : List (HeadRead × List WhereAt)) :
    whereElection (shapeAtRead p.prelude.graph p.original.scope.input.argument.call.receiver) rows =
      whereElection p.original.scope.receiver rows := by
  have graphAgreement := (typed_plain_source _ _ _ run).2.2.1.2.2.2
  rw [← graphAgreement,original_where_election_number_inert]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
