import Yulang.GeneralDeclarativeI65I74ExactOriginalWhereWire497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open RetainedFull445 (FullProblem)

def readDirectOriginalCenter497 (p : FullProblem) (i : Nat) : Option OriginalWhereCenter497 :=
  match p.old.root.demand.arguments with
  | [root] => do
    let point ← readOpenOriginPoint497 p.old.state.core.origins root.center i
    let c : OriginalWhereCenter497 := ⟨root,point⟩
    if c.row ∈ p.old.state.core.current.ordinary.equations then some c else none
  | _ => none

theorem direct_center_read_returns_its_physical_origin497 (p : FullProblem) (i : Nat)
    (c : OriginalWhereCenter497) : readDirectOriginalCenter497 p i = some c ↔
      c.point.index = i ∧ IsOriginalWhereCenter497 p c := by
  constructor
  · intro reads
    unfold readDirectOriginalCenter497 at reads
    split at reads
    · rename_i root args
      have seen : ∃ point, readOpenOriginPoint497 p.old.state.core.origins root.center i = some point ∧
        (if (⟨root,point⟩ : OriginalWhereCenter497).row ∈ p.old.state.core.current.ordinary.equations
          then some (⟨root,point⟩ : OriginalWhereCenter497) else none) = some c := by
        simpa only [bind,Option.bind_eq_some_iff] using reads
      obtain ⟨point,read,backed⟩ := seen
      by_cases written : (⟨root,point⟩ : OriginalWhereCenter497).row ∈ p.old.state.core.current.ordinary.equations
      · have eq : (⟨root,point⟩ : OriginalWhereCenter497) = c := by simpa [written] using backed
        subst c
        obtain ⟨idx,original⟩ := (read_open_origin_point_exact497 ..).mp read
        exact ⟨idx,args,original,written⟩
      · simp [written] at backed
    · contradiction
  · rintro ⟨idx,args,actual,belongs⟩
    rcases c with ⟨root,point⟩
    have read := (read_open_origin_point_exact497 p.old.state.core.origins root.center i point).mpr ⟨idx,actual⟩
    simp [readDirectOriginalCenter497,args,read,belongs]

def checkBackedDirectHeadReceipt497 (s : GeneralDeclarativeHead320.State) (t : Table)
    (site : Nat) (r : BackedNonIntHeadReceipt497) : Bool :=
  decide (r.equation ∈ GeneralDeclarativeWitnessOrigins350.visible t) &&
    decide (backedNonIntReceiptFrom497 (projectedAliasGraph496 s t) site r.equation = some r)

theorem direct_backed_receipt_only_reads_the_cited_equation_and_alias497
    {s : GeneralDeclarativeHead320.State} {t : Table} (att : Attached s t)
    (site : Nat) (r : BackedNonIntHeadReceipt497) :
    checkBackedDirectHeadReceipt497 s t site r = true ↔ BackedNonIntReceiptMeaning497 att site r := by
  simp only [checkBackedDirectHeadReceipt497,Bool.and_eq_true,decide_eq_true_eq,visible_iff att,
    backed_nonint_receipt_reads_the_actual_row497,projected_alias_graph_exact496 att,
    BackedNonIntReceiptMeaning497,true_and]

def directCenterConflictAt497 (p : FullProblem) (t : Table) (i j : Nat)
    (backed : BackedNonIntHeadReceipt497) : Option OriginalCenterConflict497 := do
  let site ← readDirectOriginalCenter497 p j
  let claim ← decodeOriginalTail497 p site.names i
  if checkBackedDirectHeadReceipt497 p.old.state.core.current.ordinary t site.point.field backed then
    some ⟨site,claim,backed⟩
  else none

theorem direct_center_conflict_at_index_has_exact_meaning497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (i j : Nat)
    (backed : BackedNonIntHeadReceipt497) (x : OriginalCenterConflict497) :
    directCenterConflictAt497 p t i j backed = some x ↔
      x.center.point.index = j ∧ x.backed = backed ∧ OriginalCenterConflictMeaning497 att i x := by
  simp only [directCenterConflictAt497,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨center,here,c,shape,yes⟩
    by_cases ok : checkBackedDirectHeadReceipt497 p.old.state.core.current.ordinary t center.point.field backed = true
    · have eq : (⟨center,c,backed⟩ : OriginalCenterConflict497) = x := by simpa [ok] using yes
      subst x
      obtain ⟨idx,src⟩ := (direct_center_read_returns_its_physical_origin497 ..).mp here
      obtain ⟨pos,localShape⟩ := (decode_original_tail_exact497 ..).mp shape
      exact ⟨idx,rfl,src,pos,localShape,(direct_backed_receipt_only_reads_the_cited_equation_and_alias497 att ..).mp ok⟩
    · simp [ok] at yes
  · rintro ⟨site,eq,src,idx,shape,rcpt⟩
    have read := (direct_center_read_returns_its_physical_origin497 ..).mpr ⟨site,src⟩
    have decoded := (decode_original_tail_exact497 p x.center.names i x.candidate).mpr ⟨idx,shape⟩
    have yes := (direct_backed_receipt_only_reads_the_cited_equation_and_alias497 att ..).mpr rcpt
    refine ⟨x.center,read,x.candidate,decoded,?_⟩
    rw [← eq]
    cases x
    simp [yes]

def checkDirectOriginalMismatchWire497 (p : FullProblem) (t : Table)
    (w : OriginalCenterConflictWire497) : Bool :=
  (directCenterConflictAt497 p t w.index w.centerOrigin.index w.backed).any
    (fun r => decide (r.wire = w))

theorem direct_original_mismatch_wire_is_exact497
    {p : FullProblem} {t : Table} (att : Attached p.old.state.core.current.ordinary t)
    (w : OriginalCenterConflictWire497) :
    checkDirectOriginalMismatchWire497 p t w = true ↔
      ∃ r, OriginalCenterConflictMeaning497 att w.index r ∧ r.wire = w := by
  simp only [checkDirectOriginalMismatchWire497,Option.any_eq_true,
    direct_center_conflict_at_index_has_exact_meaning497 att,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨_,_,rel⟩,eq⟩
    exact ⟨r,rel,eq⟩
  · rintro ⟨r,rel,eq⟩
    exact ⟨r,⟨congrArg (fun x : OriginalCenterConflictWire497 => x.centerOrigin.index) eq,
      congrArg OriginalCenterConflictWire497.backed eq,rel⟩,eq⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
