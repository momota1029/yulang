import Yulang.GeneralDeclarativeI65I74G21OpenCompilerBoundary536
import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.CandidateTape485
open GeneralDeclarativeI65.I72.WholeMerge517

private theorem compiled_open_arguments_read_the_whole_input536
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {palette : SignedPalette486 n}
    {i : Nat} {permit : CandidateVisitKey485 n → Bool} {a : Nat}
    {roots : List (Fin n)} {keys wires}
    (ran : compileOpenArguments519 p gd pos rel palette i permit a roots = some (keys,wires))
    (j : Nat) {root : Fin n} (atRoot : roots[j]? = some root) :
    ∃ start, readOriginalOpenStart519 p gd pos i (a+j) root = some start := by
  induction roots generalizing a keys wires j with
  | nil => simp at atRoot
  | cons first rest ih =>
    obtain ⟨head,read,tail⟩ := Option.bind_eq_some_iff.mp ran
    cases j with
    | zero =>
      have eq : first = root := Option.some.inj atRoot
      subst root
      exact ⟨head,read⟩
    | succ j =>
      obtain ⟨_,_,afterFootprint⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨ks,ws⟩,onRest,_⟩ := Option.bind_eq_some_iff.mp afterFootprint
      have on := ih onRest j atRoot
      have eq : a+j.succ = a+1+j := by omega
      rw [eq]
      exact on

theorem successful_nonunary_actual_input_blocks_the_existing_candidate_packet_producer536
    {p : FullProblem} {w tape out}
    (view : projectOriginalMixedHead p.old.state.core p.old.root w tape = some out)
    (nonunary : tape.length ≠ 1)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (roots : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    compileOpenCandidate519 p gd pos rel palette roots permit w.candidateOrdinal = none := by
  cases h : compileOpenCandidate519 p gd pos rel palette roots permit w.candidateOrdinal with
  | none => rfl
  | some candidate =>
    obtain ⟨a⟩ := positive_projection_has_exact_original_assembly view
    have inside := (List.getElem?_eq_some_iff.mp a.input.requestAt).1
    obtain ⟨⟨raw,d⟩,atSeat,body⟩ := Option.bind_eq_some_iff.mp h
    change (if (decide (d.head.length = p.old.root.demand.arguments.length) &&
        decide (roots.length = p.old.root.demand.arguments.length)) = true then
      (do
        let (keys,wires) ← compileOpenArguments519 p gd pos rel palette w.candidateOrdinal (permit raw) 0 roots
        pure (⟨raw,keys,⟨w.candidateOrdinal,wires⟩⟩ : ComputedOriginalCandidate486 n))
      else none) = some candidate at body
    split at body
    · rename_i arities
      have same : roots.length = p.old.root.demand.arguments.length :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp arities).2
      have valid : w.argumentOrdinal < roots.length := by simpa only [same] using inside
      obtain ⟨⟨keys,wires⟩,formed,_⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨start,source⟩ := compiled_open_arguments_read_the_whole_input536 formed
        w.argumentOrdinal (List.getElem?_eq_getElem valid)
      have actual : (readOriginalOpenStart519 p gd pos w.candidateOrdinal
          (0+w.argumentOrdinal) roots[w.argumentOrdinal]).isSome = true := by
        rw [source]
        rfl
      rw [Nat.zero_add,supported_nonunary_projection_is_unread_by_the_old_signed_start536
        view nonunary gd pos] at actual
      cases actual
    · cases body

private theorem a_missing_mapM_cell_blocks_the_complete_roster536 {A B : Type} {f : A → Option B} {xs : List A}
    {a : A} (here : a ∈ xs) (unread : f a = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases here
  | cons one rest ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp here with rfl|later
    · simp [unread]
    · rw [ih later]
      cases f one <;> rfl

theorem successful_nonunary_actual_input_blocks_the_old_complete_signed_producer536
    {p : FullProblem} {w tape out}
    (view : projectOriginalMixedHead p.old.state.core p.old.root w tape = some out)
    (nonunary : tape.length ≠ 1)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    produceOpenSignedReceipt519 p gd pos rel permit = none := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly view
  have addr : w.candidateOrdinal ∈ List.range (visible485 p).length :=
    List.mem_range.mpr ((List.getElem?_eq_some_iff.mp a.input.candidateAt).1)
  have every (palette : SignedPalette486 n) (roots : List (Fin n)) :
      compileOpenRoster519 p gd pos rel palette roots permit = none :=
    a_missing_mapM_cell_blocks_the_complete_roster536 addr
      (successful_nonunary_actual_input_blocks_the_existing_candidate_packet_producer536
        view nonunary gd pos rel palette roots permit)
  unfold produceOpenSignedReceipt519
  cases got : computedOriginalRootCertificates487 p.old.state.core pos rel
    (p.old.root.demand.arguments.map (·.lower)) with
  | none => rfl
  | some cert =>
    simp only [bind,Option.bind]
    split <;> simp [every]

end Yulang.G21OriginalKind535
