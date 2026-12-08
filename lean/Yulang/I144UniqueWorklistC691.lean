import Yulang.I144CapturedProofC691

/-! The actual worklist has at most one result when edge inspection
never splits. Nonemptiness comes separately from exact model readback,
so this proof need not kernel-reduce the whole worklist for each input. -/
namespace Yulang.I144.C691.UniqueWorklist
open FiniteBranchingWorklist (Branch State initial pending advance)
open Core.PresenceGeneration (TyTerm)
open CommonSymbolicBoundInspection
open PresenceOpenTailGenerationLowering (Pool)
open CommonGeneratedBoundInspection (PoolSource PoolOutput ofNode)
open CommonBoundRefInspection (Ref sourceLayer dispatch dispatchOriginal rawInspect prune)

theorem flatMap_at_most_one {α β : Type} (xs : List α) (f : α → List β)
    (small : xs.length ≤ 1) (part : ∀ x, (f x).length ≤ 1) :
    (xs.flatMap f).length ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x tail =>
    have empty : tail = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small))
    subst tail
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using part x

theorem worklist_at_most_one {E A : Type} [DecidableEq E]
    (inv : List E) (rigid : List E → List E) (inspect : E → List (Branch E A))
    (unique : ∀ e, (inspect e).length ≤ 1)
    (edges : List E) (aux : List A) : (FiniteBranchingWorklist.run inv rigid inspect edges aux).length ≤ 1 := by
  unfold FiniteBranchingWorklist.run
  generalize hcap : inv.length = k
  generalize hinit : initial edges aux = st
  clear hcap hinit edges aux
  induction k generalizing st with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    conv =>
      lhs
      arg 1
      whnf
    split
    · exact Nat.le_refl 1
    · rename_i e h
      exact flatMap_at_most_one _ _ (unique e) (fun _ => ih _)

def noDefault : TyTerm α → Bool
  | .recordDefault .. => false
  | _ => true

def NoDefaultSource : Source Rows Node → Prop
  | .recordDefault .. => False
  | _ => True

theorem required_small {Rows Node : Type} (p : Source Rows Node) (nd : NoDefaultSource p)
    (l : Nat) (x : Option Node) : (inspectRequired p l x).length ≤ 1 := by
  cases p <;> try (first | contradiction | exact Nat.le_refl 1 | exact Nat.zero_le _)
  case rigid r => cases r <;> first | exact Nat.le_refl 1 | exact Nat.zero_le _
  case record k a b => simp only [inspectRequired]; split <;> exact Nat.le_refl 1

theorem optional_small {Rows Node : Type} (p : Source Rows Node) (nd : NoDefaultSource p)
    (l : Nat) (x : Option Node) : (inspectOptional p l x).length ≤ 1 := by
  cases p <;> try (first | contradiction | exact Nat.le_refl 1 | exact Nat.zero_le _)
  case rigid r => cases r <;> first | exact Nat.le_refl 1 | exact Nat.zero_le _
  case record k a b => simp only [inspectOptional]; split <;> exact Nat.le_refl 1

theorem width_small {Rows Node : Type} (p : Source Rows Node) : (inspectWidth p).length ≤ 1 := by
  cases p <;> try (first | exact Nat.le_refl 1 | exact Nat.zero_le _)
  case rigid r => cases r <;> first | exact Nat.le_refl 1 | exact Nat.zero_le _

theorem rigid_small {Rows Node : Type} (p : Source Rows Node) (r : Rigid Rows Node) (k : BoundRef Node) :
    (inspectRigid p r k).length ≤ 1 := by
  cases p <;> cases r <;> first | exact Nat.le_refl 1 | exact Nat.zero_le _

theorem original_small (p : Pool m) (sr target : Ref p) (l : PoolSource p)
    (good : NoDefaultSource l) (t : TyTerm (Fin m)) (ht : t ∈ p.terms) :
    (dispatchOriginal p sr l t ht target).length ≤ 1 := by
  cases t <;> first
    | exact Nat.le_refl 1
    | exact Nat.zero_le _
    | exact width_small l
    | exact required_small l good _ _
    | exact rigid_small l _ _

theorem dispatch_small (p : Pool m) (sr target : Ref p) (l : PoolSource p) (good : NoDefaultSource l) :
    (dispatch p sr l target).length ≤ 1 := by
  cases target <;> first
    | exact original_small p sr _ l good _ _
    | exact Nat.le_refl 1
    | exact Nat.zero_le _
    | exact width_small l
    | exact required_small l good _ _
    | exact optional_small l good _ _

theorem node_safe (p : Pool m) (t : TyTerm (Fin m)) (ht : t ∈ p.terms)
    (okay : noDefault t = true) (l : PoolSource p) (h : ofNode p t ht = some l) :
    NoDefaultSource l := by
  cases t <;> simp only [ofNode,Option.some.injEq] at h <;> subst_vars <;> first | contradiction | trivial

theorem inspect_small (p : Pool m) (okay : p.terms.all noDefault = true) (a b : Ref p) :
    (CommonBoundRefInspection.inspect p a b).length ≤ 1 := by
  have raw : (rawInspect p a b).length ≤ 1 := by
    unfold rawInspect
    split
    · exact Nat.zero_le _
    · rename_i l got
      apply dispatch_small
      cases a <;> simp only [sourceLayer,Option.some.injEq] at got
      · rename_i index
        exact node_safe p _ (p.at_mem index) (List.all_eq_true.mp okay _ (p.at_mem index)) l got
      · subst l; trivial
      all_goals contradiction
  exact Nat.le_trans (List.length_filter_le _ _) raw

theorem bound_worklist_small (p : Pool m) (okay : p.terms.all noDefault = true)
    (edges : List (CommonBoundRefWorklist.Edge p)) :
    (CommonBoundRefWorklist.run p edges).length ≤ 1 := by
  apply worklist_at_most_one
  intro edge
  simpa only [CommonBoundRefWorklist.inspect, CommonBoundRefBranches.splitOutput,
    List.length_map,List.length_attach] using inspect_small p okay edge.1.val edge.2.val

theorem row_small (problem : CommonSignedUnionCompilation.Problem s n) :
    (CommonSignedUnionCompilation.solve problem).length ≤ 1 := by
  simp only [CommonSignedUnionCompilation.solve,List.length_map,CommonSignedChoiceSolver.solve]
  split
  · exact Nat.le_refl 1
  · exact Nat.zero_le _

theorem value_solve_small (atoms : List (PresenceNormalForm.Atom (Fin n)))
    (effect : CommonSignedUnionCompilation.Problem s n)
    (okay : (CommonPresenceConstraintGraph.splitAtoms atoms).pool.terms.all noDefault = true) :
    (CommonSignedValueUnionSolver.solve atoms effect).length ≤ 1 := by
  unfold CommonSignedValueUnionSolver.solve
  exact flatMap_at_most_one _ _ (bound_worklist_small _ okay _) (fun _ => by rw [List.length_map]; exact row_small _)

theorem clause_small (c : CommonEffectClauses.Clause s (Option Empty))
    (okay : (CommonPresenceConstraintGraph.splitAtoms
      (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack c))).pool.terms.all noDefault = true) :
    (Yulang.I141.C675.solveClause c).length ≤ 1 := by
  simp only [Yulang.I141.C675.solveClause]
  split
  · exact Nat.zero_le _
  · rw [List.length_map]
    exact value_solve_small _ _ okay

end Yulang.I144.C691.UniqueWorklist
