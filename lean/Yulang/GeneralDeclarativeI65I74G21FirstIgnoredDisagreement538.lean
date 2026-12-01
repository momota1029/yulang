import Yulang.GeneralDeclarativeI65I74G21ActualJointSolution538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Parameter Registry Declaration)
open CommonRoleRegularGraph (Graph)
open CommonRoleGraphBisimulation (View observe ObservationallyEqual)

theorem a_declared_erasure_disagreement_exposes_a_real_aligned_slot538
    {full erased : Graph n} {decl : Declaration} {as bs : List (Kind × Fin n)} (d : Nat)
    (left : as.map Prod.fst = decl.map Parameter.kind)
    (right : bs.map Prod.fst = decl.map Parameter.kind)
    (fullDiff : as.map (fun e => observe full d e.2) ≠ bs.map (fun e => observe full d e.2))
    (keptSame : ∀ t, (keptDeclaredChildren538 decl as).map (observe erased t) =
      (keptDeclaredChildren538 decl bs).map (observe erased t)) :
    ∃ (ordinal : Nat) (p : Parameter) (a b : Kind × Fin n),
      decl[ordinal]? = some p ∧ as[ordinal]? = some a ∧ bs[ordinal]? = some b ∧
      a.1 = p.kind ∧ b.1 = p.kind ∧ observe full d a.2 ≠ observe full d b.2 ∧
      (p.variance = .unused ∨ ObservationallyEqual erased a.2 b.2) := by
  induction decl generalizing as bs with
  | nil => cases as <;> cases bs <;> simp_all
  | cons p ps ih =>
    cases as with
    | nil => simp at left
    | cons a as =>
      cases bs with
      | nil => simp at right
      | cons b bs =>
        have shapeA := List.cons.inj left
        have shapeB := List.cons.inj right
        have next : ∀ t, (keptDeclaredChildren538 ps as).map (observe erased t) =
            (keptDeclaredChildren538 ps bs).map (observe erased t) := by
          intro t
          have equal := keptSame t
          by_cases ignored : p.variance = .unused
          · simpa only [keptDeclaredChildren538,ignored,ite_true] using equal
          · simp only [keptDeclaredChildren538,ignored,ite_false,List.map_cons,List.cons.injEq] at equal
            exact equal.2
        by_cases agrees : observe full d a.2 = observe full d b.2
        · have diff : as.map (fun e => observe full d e.2) ≠ bs.map (fun e => observe full d e.2) :=
            fun eq => fullDiff (by simp only [List.map_cons,agrees,eq])
          obtain ⟨i,param,x,y,atParam,atLeft,atRight,kx,ky,disagreed,scope⟩ :=
            ih shapeA.2 shapeB.2 diff next
          exact ⟨i+1,param,x,y,atParam,atLeft,atRight,kx,ky,disagreed,scope⟩
        · refine ⟨0,p,a,b,rfl,rfl,rfl,shapeA.1,shapeB.1,agrees,?_⟩
          by_cases ignored : p.variance = .unused
          · exact .inl ignored
          · refine .inr (fun t => ?_)
            have equal := keptSame t
            simp only [keptDeclaredChildren538,ignored,ite_false,List.map_cons,List.cons.injEq] at equal
            exact equal.1

/-- Each ordinary step follows a real used operand on both sides; the
terminal step records the first ignored slot along this witness. -/
inductive ScopeDisagreementTrace538 (g : SortedGraph537 n) (reg : Registry) : Fin n → Fin n → Prop
  | ignored {i j : Fin n} {key ordinal : Nat}
      {as bs : List (Kind × Fin n)} {decl : Declaration} {p : Parameter} {a b : Kind × Fin n} {depth : Nat}
      (left : g i = .nominal key as) (right : g j = .nominal key bs)
      (known : reg[key]? = some decl) (param : decl[ordinal]? = some p)
      (aRead : as[ordinal]? = some a) (bRead : bs[ordinal]? = some b)
      (ignored : p.variance = .unused)
      (kind : p.kind = .value)
      (different : observe (sortedToGraph537 g) depth a.2 ≠ observe (sortedToGraph537 g) depth b.2) :
      ScopeDisagreementTrace538 g reg i j
  | descended {i j : Fin n} {key ordinal : Nat}
      {as bs : List (Kind × Fin n)} {decl : Declaration} {p : Parameter} {a b : Kind × Fin n}
      (left : g i = .nominal key as) (right : g j = .nominal key bs)
      (known : reg[key]? = some decl) (param : decl[ordinal]? = some p)
      (aRead : as[ordinal]? = some a) (bRead : bs[ordinal]? = some b)
      (used : p.variance ≠ .unused)
      (h : ScopeDisagreementTrace538 g reg a.2 b.2) :
      ScopeDisagreementTrace538 g reg i j

theorem distinct_full_observations_with_equal_declared_erasure_have_an_original_ignored_value_trace538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (registry : ScopedDeclaredRegistry538 g reg) (d : Nat) :
    ∀ i j, ObservationallyEqual (erasedDeclaredGraph538 g reg) i j →
      observe (sortedToGraph537 g) d i ≠ observe (sortedToGraph537 g) d j →
      ScopeDisagreementTrace538 g reg i j := by
  induction d with
  | zero => intro _ _ _ diff; exact False.elim (diff rfl)
  | succ d ih =>
    intro i j same diff
    have ci := closed i
    have cj := closed j
    cases hi : g i <;> cases hj : g j <;>
      simp only [completeSortedNode537,hi,hj] at ci cj
    all_goals try contradiction
    case ground.ground a b =>
      have eq := same 1
      simp only [observe,erasedDeclaredGraph538,hi,hj,SortedNode537.node,View.scalar.injEq] at eq
      have equal := ground_color_codes_are_injective537 eq
      exact False.elim (diff (by simp [observe,sortedToGraph537,hi,hj,SortedNode537.node,equal]))
    case ground.nominal a key es =>
      obtain ⟨decl,found,_⟩ := registry j key es hj
      have eq := same 1
      simp [observe,erasedDeclaredGraph538,hi,hj,found,SortedNode537.node] at eq
    case nominal.ground key es b =>
      obtain ⟨decl,found,_⟩ := registry i key es hi
      have eq := same 1
      simp [observe,erasedDeclaredGraph538,hi,hj,found,SortedNode537.node] at eq
    case nominal.nominal key as other bs =>
      obtain ⟨da,qa,ka⟩ := registry i key as hi
      obtain ⟨db,qb,kb⟩ := registry j other bs hj
      have head := same 1
      simp only [observe,erasedDeclaredGraph538,hi,hj,qa,qb,View.nominal.injEq] at head
      obtain ⟨rfl,_⟩ := head
      have tableEq := Option.some.inj (qa.symm.trans qb)
      subst db
      have kept : ∀ t, (keptDeclaredChildren538 da as).map (observe (erasedDeclaredGraph538 g reg) t) =
          (keptDeclaredChildren538 da bs).map (observe (erasedDeclaredGraph538 g reg) t) := by
        intro t
        have eq := same (t+1)
        simp only [observe,erasedDeclaredGraph538,hi,hj,qa,View.nominal.injEq,true_and] at eq
        exact eq
      have unequal : as.map (fun e => observe (sortedToGraph537 g) d e.2) ≠
          bs.map (fun e => observe (sortedToGraph537 g) d e.2) := by
        intro q
        apply diff
        simp only [observe,sortedToGraph537,hi,hj,SortedNode537.node,List.map_map,Function.comp_def,q]
      obtain ⟨ordinal,p,a,b,hp,ha,hb,kinda,kindb,different,which⟩ :=
        a_declared_erasure_disagreement_exposes_a_real_aligned_slot538 d ka kb unequal kept
      have value : p.kind = .value := by
        cases query : p.kind with
        | value => rfl
        | row =>
          have left := a_verified_row_vertex_is_an_empty_effect_ground538 closed
            ((ci a (List.mem_of_getElem? ha)).trans (kinda.trans query))
          have right := a_verified_row_vertex_is_an_empty_effect_ground538 closed
            ((cj b (List.mem_of_getElem? hb)).trans (kindb.trans query))
          exact False.elim (different (by cases d <;> simp [observe,sortedToGraph537,left,right]))
      by_cases ignored : p.variance = .unused
      · exact .ignored hi hj qa hp ha hb ignored value different
      · exact .descended hi hj qa hp ha hb ignored (ih a.2 b.2 (which.resolve_left ignored) different)

theorem canonical_carrier_vs_declared_equality_disagreement_has_a_source_slot_explanation538
    {g : SortedGraph537 n} {reg : Registry} {i j : Fin n}
    (closed : ExactSortedClosure537 g) (registry : ScopedDeclaredRegistry538 g reg)
    (valueI : (g i).kind = .value) (valueJ : (g j).kind = .value)
    (declared : EqualInAllDeclaredUnrolls538 g reg i j)
    (full : ¬ CarrierVertexSame538 g i j) :
    ScopeDisagreementTrace538 g reg i j := by
  classical
  have noObs := mt (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed i j).mp full
  change ¬ (∀ d, observe (sortedToGraph537 g) d i = observe (sortedToGraph537 g) d j) at noObs
  have hasDiff : ∃ d, observe (sortedToGraph537 g) d i ≠ observe (sortedToGraph537 g) d j := by
    apply Classical.byContradiction
    intro noDiff
    apply noObs
    intro d
    apply Classical.byContradiction
    intro notEqual
    exact noDiff ⟨d,notEqual⟩
  obtain ⟨d,diff⟩ := hasDiff
  have smaller := (erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538 closed registry valueI valueJ).mpr declared
  exact distinct_full_observations_with_equal_declared_erasure_have_an_original_ignored_value_trace538 closed registry d i j smaller diff

end Yulang.G21OriginalKind535
