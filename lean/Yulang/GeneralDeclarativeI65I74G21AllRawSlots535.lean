import Yulang.GeneralDeclarativeI65I74G21ProjectionDisjointness535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeK2Graph321 (View)
open GeneralDeclarativeInspect321 (Visit PatternK2 variable_has_no_visit)
open GeneralDeclarativeGraphRows321 (structural observed)

def FlatSlot (p : Expr) : Prop :=
  (∃ n, p = .variable n) ∨ (∃ b, p = .primitive (.scalar b) [])

theorem all_flat_raw_visits_are_root_or_an_actual_rigid_position
    {view : View} {root key site : Nat} {queries : List Expr}
    (typed : ∀ p ∈ queries, FlatSlot p) :
    Visit view root (.nominal key queries) site ↔
      site = root ∨
      ∃ (i : Nat) (b : Inference.Base) (raw : List Nat),
        queries[i]? = some (.primitive (.scalar b) []) ∧
        view root (.nominal key raw) ∧ raw[i]? = some site := by
  constructor
  · intro seen
    cases seen with
    | here => exact .inl rfl
    | nominal shape query read descend =>
      rename_i raw code child i
      rcases typed code (List.mem_of_getElem? query) with ⟨n,h⟩|⟨b,h⟩
      · subst code
        exact (variable_has_no_visit descend).elim
      · subst code
        have same := old_nullary_scalar_never_visits_a_descendant descend
        exact .inr ⟨i,b,raw,query,shape,read.trans (congrArg some same.symm)⟩
  · rintro (rfl|⟨i,b,raw,query,shape,read⟩)
    · exact .here .nominal
    · exact .nominal shape query read (.here .primitive)

private theorem option_mapM_at {A B : Type} (f : A → Option B)
    {xs : List A} {ys : List B} (ok : xs.mapM f = some ys) (i : Nat) {v : B}
    (found : ys[i]? = some v) : ∃ x, xs[i]? = some x ∧ f x = some v := by
  induction xs generalizing ys i with
  | nil =>
    simp at ok
    subst ys
    simp at found
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases hx : f x with
    | none => simp [hx] at ok
    | some first =>
      cases hr : xs.mapM f with
      | none => simp [hx,hr] at ok
      | some rest =>
        have eq : first :: rest = ys := by simpa [hx,hr] using ok
        subst ys
        cases i with
        | zero => exact ⟨x,rfl,hx.trans (congrArg some (Option.some.inj found))⟩
        | succ j => exact ih hr j found

structure OriginalProjectedAssembly
    (s : GeneralDeclarativeI65.State) (q : GeneralDeclarativeI65.Request) (w : OriginalKindWire)
    (tape : List Site) (out : Expr) where
  input : OriginalKindInput s q w
  key : Nat
  args : List GeneralDeclarationPatterns.Pattern
  emitted : List Expr
  readback : readOriginalKindInput s q w = some input
  written : input.written = .app key args
  kindCheck : checkTape s.current.environment s.modes key args.length input.left.endpoint input.right.endpoint tape = true
  run : tape.mapM (projectMixedOperand s input.left input.right key args) = some emitted
  result : out = .nominal key emitted

theorem positive_projection_has_exact_original_assembly
    {s q w tape out} (checked : projectOriginalMixedHead s q w tape = some out) :
    Nonempty (OriginalProjectedAssembly s q w tape out) := by
  unfold projectOriginalMixedHead at checked
  cases received : readOriginalKindInput s q w with
  | none => simp [received] at checked
  | some a =>
    cases atHead : a.written with
    | app key args =>
      by_cases checkedTape : checkTape s.current.environment s.modes key args.length
          a.left.endpoint a.right.endpoint tape = true
      · let f := projectMixedOperand s a.left a.right key args
        cases calculated : tape.mapM f with
        | none => simp [received,atHead,checkedTape,f,calculated] at checked
        | some children =>
          have e : Expr.nominal key children = out := by
            simpa [received,atHead,checkedTape,f,calculated] using checked
          exact ⟨⟨a,key,args,children,received,atHead,checkedTape,calculated,e.symm⟩⟩
      · simp [received,atHead,checkedTape] at checked
    | _ => simp [received,atHead] at checked

theorem original_projected_operand_keeps_its_written_argument_ordinal
    {s q w tape out} (a : OriginalProjectedAssembly s q w tape out)
    (i : Nat) {p : Expr} (atOutput : a.emitted[i]? = some p) :
    ∃ slot : Site, tape[i]? = some slot ∧ slot.ordinal = i ∧
      ((∃ binder, a.args[i]? = some (.var binder) ∧ p = .variable binder) ∨
       (∃ leaf b, a.args[i]? = some (.app leaf []) ∧ p = .primitive (.scalar b) [] ∧
        checkScalarSite s.current.environment s.modes a.key a.args.length a.input.left.endpoint
          a.input.right.endpoint slot (.app leaf []) b = true)) := by
  obtain ⟨slot,loc,read⟩ := option_mapM_at _ a.run i atOutput
  have ords := (check_tape_exact.mp a.kindCheck).2.2.2.1
  have idx := (List.getElem?_eq_some_iff.mp loc).1
  rw [checked_tape_has_exact_length a.kindCheck] at idx
  have o := congrArg (fun xs : List Nat => xs[i]?) ords
  rw [List.getElem?_map,loc,List.getElem?_range idx] at o
  have exactOrd : slot.ordinal = i := Option.some.inj o
  refine ⟨slot,loc,exactOrd,?_⟩
  rcases project_operand_preserves_written_variable_or_authorized_scalar read with
      ⟨v,child,encoded⟩|⟨leaf,b,child,encoded,scalar⟩
  · exact .inl ⟨v,exactOrd ▸ child,encoded⟩
  · exact .inr ⟨leaf,b,exactOrd ▸ child,encoded,scalar⟩

theorem checked_original_projection_has_only_exact_flat_operands
    {s q w tape out} (checked : projectOriginalMixedHead s q w tape = some out) :
    ∃ (key : Nat) (children : List Expr), out = .nominal key children ∧
      ∀ p ∈ children, FlatSlot p := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly checked
  refine ⟨a.key,a.emitted,a.result,?_⟩
  intro p member
  obtain ⟨i,atIndex⟩ := List.getElem?_of_mem member
  obtain ⟨_,_,_,⟨n,_,encoded⟩|⟨k,b,_,encoded,_⟩⟩ :=
    original_projected_operand_keeps_its_written_argument_ordinal a i atIndex
  · exact .inl ⟨n,encoded⟩
  · exact .inr ⟨b,encoded⟩

theorem any_cycle_reported_by_the_scoped_flat_projection_has_an_actual_inspected_site
    {s q w tape code root} (proj : projectOriginalMixedHead s q w tape = some code)
    (cycle : PatternK2 s.current.ordinary root code) :
    ∃ (k : Nat) (qs : List Expr) (site : Nat),
      code = .nominal k qs ∧
      GeneralDeclarativeK2Alias321.AliasCycle s.current.ordinary (observed s.current.ordinary) site ∧
      (site = root ∨
        ∃ (i : Nat) (b : Inference.Base) (children : List Nat),
          qs[i]? = some (.primitive (.scalar b) []) ∧
          structural s.current.ordinary root (.nominal k children) ∧ children[i]? = some site) := by
  obtain ⟨key,children,shape,flat⟩ := checked_original_projection_has_only_exact_flat_operands proj
  obtain ⟨site,visit,loop⟩ := cycle
  rw [shape] at visit
  exact ⟨key,children,site,shape,loop,(all_flat_raw_visits_are_root_or_an_actual_rigid_position flat).mp visit⟩

end Yulang.G21OriginalKind535
