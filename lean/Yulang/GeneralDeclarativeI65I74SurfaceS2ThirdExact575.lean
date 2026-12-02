import Yulang.GeneralDeclarativeI65I74SurfaceS2KeepExact575

/-! Concrete evidence on the I-111 third source from the frozen audit.
This keeps independent written typing apart from positive selection. -/
set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Third575
open SurfaceA1Goal570.Positive Positive575 Keep575
open Yulang.GeneralDeclarativeHead320 (Equation)

def thirdCall : Call := {captureCall with method := "show_pack", site := ⟨456,477⟩}

def thirdFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    captureFile.statements.take 10 ++ [⟨⟨444,477⟩,.invocation thirdCall⟩]⟩

theorem third_has_actual_syntax_and_call :
    SyntaxScope thirdFile ∧ CallAt thirdFile 10 thirdCall :=
  ⟨by decide +kernel,rfl⟩

private theorem third_and_keep_before_call :
    ((List.range 10).all fun i => decide
      (thirdFile.statements[i]? = captureFile.statements[i]?)) = true := by
  decide +kernel

private theorem actual_third_rec_lookup {i : Nat} {r : RecBinder} (h : RecAt thirdFile i r) :
    i = 9 ∧ r = writtenLoop := by
  have e : atStmt thirdFile i = some (.recursive r) := h
  have bound : i < 11 := Emit574.at_stmt_has_original_index e
  by_cases before : i < 10
  · have z : thirdFile.statements[i]? = captureFile.statements[i]? :=
      of_decide_eq_true (List.all_eq_true.mp third_and_keep_before_call i (List.mem_range.mpr before))
    unfold atStmt at e
    rw [z] at e
    exact actual_keep_rec_lookup e
  · have iTen : i = 10 := by omega
    subst i
    change some (Statement.invocation thirdCall) = some (Statement.recursive r) at e
    have bad := Option.some.inj e
    cases bad

private theorem third_same_rec_rows (i : Nat) (r : RecBinder) :
    RecAt thirdFile i r ↔ RecAt captureFile i r := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := actual_third_rec_lookup h
    rfl
  · intro h
    obtain ⟨rfl,rfl⟩ := actual_keep_rec_lookup h
    rfl

private theorem third_same_original_item (site : Nat ⊕ Nat) :
    SourceItem thirdFile thirdCall.item.value site ↔
      SourceItem captureFile captureCall.item.value site := by
  rfl

def thirdCallTyping : CallTyping :=
  ⟨10,thirdCall.site,⟨475,477⟩,.unitArg,.strResult,listKey,receiverType 10,itemType 10,
    .earlierReturn 9 "loop" "n" 0,[(5,"ShowPack")],some (5,"ShowPack")⟩

theorem third_actual_call_typing :
    ExactCallTyping thirdFile 10 thirdCall thirdCallTyping := by
  refine ⟨rfl,rfl,⟨rfl,rfl,by decide +kernel⟩,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,by decide,List.mem_cons_self,writtenLoop,rfl,rfl,rfl⟩,rfl,?_,?_⟩
  · intro i n m
    change (i,n) ∈ [(5,"ShowPack")] at m
    obtain ⟨h,k⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    subst i; subst n
    exact ⟨⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩,
      "a","x",⟨213,239⟩,rfl,rfl,rfl,by decide +kernel⟩
  · intro i n
    change some (5,"ShowPack") = some (i,n) ↔ [(5,"ShowPack")] = [(i,n)]
    simp

private theorem third_written_rec : WrittenRec thirdFile loopTyping :=
  ⟨⟨⟨410,442⟩,.recursive writtenLoop⟩,writtenLoop,
    rfl,rfl,rfl,rfl,rfl,by decide +kernel,rfl,rfl,rfl,by decide,rfl⟩

private theorem third_rec_receipt_exact (x : RecTyping) :
    x ∈ [loopTyping] ↔ WrittenRec thirdFile x := by
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    exact third_written_rec
  · intro ok
    have part := ok
    obtain ⟨s,r,loc,sh,_,_,_,_,_,_,_,_,_⟩ := part
    have read : RecAt thirdFile x.owner r := by unfold RecAt atStmt; rw [loc]; exact congrArg some sh
    exact one_written_recursive_receipt_per_owner ok third_written_rec (actual_third_rec_lookup read).1

def thirdTypedPrefix : TypedPrefix :=
  {keepTypedPrefix with call := thirdCallTyping}

theorem the_real_recursive_where_input_has_an_exact_S2_prefix :
    ExactPrefix thirdFile 10 thirdCall (Emit574.emittedTape thirdFile 10) thirdTypedPrefix := by
  refine ⟨⟨rfl,?_⟩,third_actual_call_typing,third_rec_receipt_exact,by decide,?_,?_⟩
  · exact Emit574.emitted_tape_reads_actual_call
      (Emit574.syntax_scope_has_text_and_spans third_has_actual_syntax_and_call.1).1
        third_has_actual_syntax_and_call.2
  · intro e
    have same : SourceEquation thirdFile 10 thirdCall e ↔ SourceEquation captureFile 10 captureCall e := by
      simp only [SourceEquation,third_same_rec_rows,third_same_original_item]
    exact (keep_all_raw_equations_are_written e).trans same.symm
  · intro e
    have same : SourceInterval thirdFile 10 thirdCall e ↔ SourceInterval captureFile 10 captureCall e := by
      simp only [SourceInterval,third_same_rec_rows,third_same_original_item]
    exact (keep_all_raw_intervals_are_written e).trans same.symm

theorem the_same_S2_prefix_needs_no_positive_source_selection (s : Election) :
    ¬ Selects thirdFile thirdCall s := by
  intro h
  have stop : false = true := h.1
  contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Third575
