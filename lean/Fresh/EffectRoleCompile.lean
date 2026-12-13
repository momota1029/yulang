import Fresh.UnionAction

/-! Compiling an isolated mixed chain as a closed scalar action. -/
namespace Fresh.Effect.Branch.Method.Mixed.Chain
open Fresh.Components (Graph)
open Fresh.RoleDemand (Entails)
variable {n : Nat}
open Fresh.Interval.UnionFlow (Action)

def compile (w : Catalog n) (e : Chain n) (fuel : Nat) : Option Action :=
  match h : lower w e with
  | none => none
  | some p =>
    if Action.boundary p.summary then
      some (Action.checked fuel p (expansion ((exact ..).mp h)))
    else none

theorem compile_exact (w : Catalog n) (e fuel) :
    (compile w e fuel).isSome = true ↔
      ∃ p, Typing w e p ∧ Action.Closed p.summary := by
  simp only [← exact,← Action.boundary_exact]
  unfold compile
  split <;> rename_i h <;> simp [h]

theorem end_to_end {w : Catalog n} {e fuel a} (ok : compile w e fuel = some a) :
    ∃ p, Typing w e p ∧ Action.Closed p.summary ∧
      a.infer = some (Action.mask p.summary) ∧
      a.emit = some ⟨n,Machine.emit p.expanded,fuel⟩ ∧
      a.eval.Safe (fun k => Action.mask p.summary k = true) ∧
      ∃ budget v, point v ∈ p.summary.vals ∧
        p.expanded.run {} = .ret (some v) ∧
        Machine.Seg.run budget (Machine.Seg.start (Machine.emit p.expanded)) =
          some (.ret (some v)) := by
  unfold compile at ok
  split at ok
  · contradiction
  next p h =>
    split at ok
    · rename_i closed
      cases ok
      have ty := (exact ..).mp h
      have can := (Action.boundary_exact ..).mp closed
      let a := Action.checked fuel p (expansion ty)
      have adm : a.Admits (fun _ => True) := by
        exact ⟨p,⟨rfl,expansion ty⟩,can.1,fun x m => (can.2 x m).imp fun _ eq => ⟨eq,trivial⟩⟩
      have inferred : a.infer = some (Action.mask p.summary) := by
        simp [Action.infer,a,Action.checked,closed]
      refine ⟨p,ty,can,inferred,rfl,?_,?_⟩
      · simpa only [Action.out,inferred,Option.getD_some,and_true] using Action.safe adm
      · obtain ⟨q,v,_,budget,t,r,_,_,run⟩ := Action.reaches
          (x := .action p.expanded) (budget := fuel) adm
        have eq : p = q := Option.some.inj
          (((Method.Source.exact ..).mpr (show (Method.Source.action p.expanded).Typing p from
            ⟨rfl,expansion ty⟩)).symm.trans ((Method.Source.exact ..).mpr t))
        subst q
        have safe := p.expanded.closed ((Term.exact ..).mpr (expansion ty))
        rw [r] at safe
        obtain ⟨_,eq,mem⟩ := safe
        cases eq
        exact ⟨budget,v,mem,r,run⟩
    · contradiction

variable (w : Catalog n) (g : Graph)

theorem compile_iff (e fuel a) :
    compile (w.requiring g) e fuel = some a ↔ compile w e fuel = some a ∧ Supported w g e := by
  unfold compile
  split
  · rename_i fail
    split
    · simp
    · rename_i ok
      have bad := fun h => ((lower_iff w g ..).mpr ⟨ok,h⟩).symm.trans fail
      simp [show ¬ Supported w g e from fun h => by cases bad h]
  · rename_i p ok
    obtain ⟨pre,ready⟩ := (lower_iff w g ..).mp ok
    simp only [ready,and_true]
    split <;> split
    all_goals
      rename_i eq
      have same := pre.symm.trans eq
      first
      | cases Option.some.inj same; simp [*]
      | cases same

/-- Reordering, redundant edges and even different presentations with
    identical consequences leave failures and generated actions unchanged. -/
theorem compile_congr {h : Graph} (same : ∀ r s, Entails g r s ↔ Entails h r s)
    (e fuel) : compile (w.requiring g) e fuel = compile (w.requiring h) e fuel := by
  have eq : w.completeAt g = w.completeAt h := by
    funext r a
    apply Bool.eq_iff_iff.mpr
    simp only [Catalog.completeAt_exact,Catalog.Ready,same]
  unfold Catalog.requiring
  rw [eq]

end Fresh.Effect.Branch.Method.Mixed.Chain
