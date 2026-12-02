import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSource583

/-! Discharge all C582 input evidence for an arbitrary in-scope source
recursive operand. In particular the raw ordinal-one RHS and the order
of the three directed edges are derived from the computation, not mere
membership in a set of relations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open Raw576

private theorem only_original_recursive_row {f : File} {i : Nat}
    {s : Located Statement} {r : RecBinder} (scope : SyntaxScope f)
    (has : (i,s,r) ∈ recursiveRows f) : recursiveRows f = [(i,s,r)] := by
  have unique : ∀ a ∈ recursiveRows f, a = (i,s,r) := by
    rintro ⟨j,s',r'⟩ mem
    have realI := (original_rec_row.mpr ⟨s,has⟩ : RecAt f i r)
    have realJ := (original_rec_row.mpr ⟨s',mem⟩ : RecAt f j r')
    have same := Coherence576.written_recursive_owner_unique scope realJ realI
    subst j
    obtain ⟨get,recorded⟩ := recursiveRows_exact.mp has
    obtain ⟨get',recorded'⟩ := recursiveRows_exact.mp mem
    have sameS := Option.some.inj (get'.symm.trans get)
    subst s'
    have sameR := Statement.recursive.inj (recorded'.symm.trans recorded)
    subst r'
    rfl
  cases rows : recursiveRows f with
  | nil => simp [rows] at has
  | cons hd tl =>
    have atHead : hd = (i,s,r) := unique _ (rows.symm ▸ List.mem_cons_self)
    subst hd
    cases tl with
    | nil => rfl
    | cons second others =>
      have atSecond : second = (i,s,r) :=
        unique _ (rows.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      subst second
      have nodup := recursiveReceipts_nodup f
      simp [recursiveReceipts,rows] at nodup

private theorem recursive_items_read_the_original_filtered_rows (f : File)
    (n : String) (arg : Nat) :
    sourceItems f (.recCall n arg) =
      (recursiveRows f).filterMap (fun (i,_,r) => if r.name = n then some (.inr i) else none) := by
  unfold sourceItems recursiveRows
  rw [List.filterMap_filterMap]
  congr 1
  funext x
  obtain ⟨s,i⟩ := x
  cases h : s.value <;> simp [recursiveRowAt,h]

theorem every_in_scope_recursive_operand_yields_the_entire_written_payload
    {f : File} {q : Nat} {c : Call} {t : Tape} {n : String} {arg : Nat}
    (scope : SyntaxScope f) (call : CallAt f q c) (tape : ExactTape f q c t)
    (operand : c.item.value = .recCall n arg) :
    ∃ p r, WrittenPayload f q c t p r := by
  obtain ⟨a,readOrigin,writtenOrigin⟩ := Items576.itemOrigin_exact scope call
  cases a with
  | writtenEnum i n' tag => simp [WrittenItem,operand] at writtenOrigin
  | earlierReturn i n' param arg' =>
    have hguard := writtenOrigin
    simp only [WrittenItem,operand] at hguard
    obtain ⟨rfl,rfl,_,_,r,real,hn,hparam⟩ := hguard
    obtain ⟨s,atRow,isRec⟩ := original_get_row real
    have mem := recursiveRows_exact.mpr ⟨atRow,isRec⟩
    have rows := only_original_recursive_row scope mem
    have items : sourceItems f c.item.value = [.inr i] := by
      rw [operand,recursive_items_read_the_original_filtered_rows,rows]
      simp [hn]
    let p := Lower576.fromOrigin f q c (.earlierReturn i n param arg)
    let rr := recursiveReceipt i s r
    have exec : Lower576.lower t = some p := by
      rw [Coherence576.lower_exact_tape_read_formula tape,readOrigin]
      rfl
    have exactP := Lower576.original_prefix_exact scope call tape writtenOrigin
    refine ⟨p,rr,tape,exec,exactP,?_,?_,?_,?_⟩
    · simp [p,Lower576.fromOrigin,recursiveReceipts,rows,rr]
    · exact ⟨n,arg,operand,by simp [p,rr,Lower576.fromOrigin,Lower576.callTyping,recursiveReceipt,hparam]⟩
    · simp [p,rr,Lower576.fromOrigin,equations,items,rows,itemEquation,RecRhsRow,recursiveReceipt]
    · simp [p,rr,Lower576.fromOrigin,Lower576.callTyping,intervals,items,rows,itemIntervals,recursiveReceipt]

theorem actual_source_solve_needs_no_supplied_prefix_or_model
    {f : File} {q : Nat} {c : Call} {n : String} {arg : Nat}
    (scope : SyntaxScope f) (call : CallAt f q c)
    (operand : c.item.value = .recCall n arg) :
    ∃ t p r a s, Emit574.emit f q = some t ∧ WrittenPayload f q c t p r ∧
      lowerWrittenRecursiveComponent t = some a ∧
      originalEdges.map (fun (u,v) => (a.physical u,a.physical v)) = p.intervals ∧
      Function.Injective a.physical ∧ RegularSolution a s := by
  let t := Emit574.emittedTape f q
  have tape := Emit574.executable_tape_has_every_original_field scope call
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload scope call tape operand
  refine ⟨t,p,r,componentOfPrefix p r,fromKnownCache (componentOfPrefix p r),rfl,raw,?_,?_,?_,?_⟩
  · exact actual_source_operand_selects_the_exact_written_receipt raw
  · exact component_of_written_payload_preserves_all_edges raw
  · exact component_of_written_payload_has_distinct_physical_nodes raw
  · exact actual_solver_gives_the_regular_principal_solution _

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
