import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileLex596

/-! Per-statement roundtrips describe what the scanner recognizes without
mentioning the resolver, output equality, or the reconstructed-file gate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Head Operand Located word spelling operandText quoted)

/-- A complete source row includes its first terminating newline. -/
def WrittenRow (s : Stmt) (tail : Input) : Input :=
  s.spell.toList ++ "\n".toList ++ tail

def ReadsRow (s : Stmt) : Prop :=
  ∀ tail, scanStmt (WrittenRow s tail) = some (s,tail)

theorem start_enum (t : Input) : scanStmt ("enum ".toList ++ t) = scanEnum ("enum ".toList ++ t) := rfl
theorem start_role (t : Input) : scanStmt ("role ".toList ++ t) = scanRole ("role ".toList ++ t) := rfl
theorem start_impl (t : Input) : scanStmt ("impl ".toList ++ t) = scanImpl ("impl ".toList ++ t) := rfl
theorem start_my (t : Input) : scanStmt ("my ".toList ++ t) = scanMy ("my ".toList ++ t) := rfl

set_option maxHeartbeats 1000000

macro "scan_finish" : tactic => `(tactic|
  (repeat
    first
    | simp (config := { failIfUnchanged := true }) only
        [Option.bind_eq_bind, Option.bind_some, Option.pure_def, eat_append]
    | rewrite [scan_word_spelling] <;> try (first | assumption | exact (by rfl : stops _ _))
    | rewrite [scan_nat_spelling] <;> try (first | assumption | exact (by rfl : stops _ _))
    | rewrite [scan_type_spelling] <;> try (first | assumption | exact (by rfl : stops _ _))
    | rewrite [scan_head_spelling] <;> try (first | assumption | exact (by rfl : stops _ _))
    | rewrite [scan_quoted_spelling] <;> try assumption)
  <;> try rfl)

theorem scan_enum_row {n tag : String} (hn : word n = true) (ht : word tag = true) :
    ReadsRow (.enum n tag) := by
  intro tail
  simp only [String.toList_append,List.append_assoc, WrittenRow, Stmt.spell, start_enum, scanEnum]
  scan_finish

def LexRole (r : Role) : Prop :=
  word r.name = true ∧ word r.binder = true ∧ word r.receiver = true ∧
    word r.method = true ∧ ∀ o, r.out = some o → word o = true

def outNamePrefix (o : Option String) : String :=
  match o with | none => "" | some n => "type " ++ n ++ "\n    "

theorem scan_out_name_before_method {o : Option String} {tail : Input}
    (ok : ∀ n, o = some n → word n = true) :
    scanOutName ((outNamePrefix o).toList ++ ("our ".toList ++ tail)) =
      some (o,"our ".toList ++ tail) := by
  cases o with
  | none => rfl
  | some n =>
    have hw := ok n rfl
    simp only [outNamePrefix,String.toList_append,List.append_assoc,scanOutName]
    have pref : (("type ".toList ++
        (n.toList ++ ("\n    ".toList ++ ("our ".toList ++ tail)))).head? == some 't') = true := rfl
    rw [pref]
    simp only [ite_true]
    scan_finish

theorem scan_role_row {d : Role} (ok : LexRole d) : ReadsRow (.role d) := by
  obtain ⟨hn,hb,hr,hm,ho⟩ := ok
  intro tail
  change scanStmt (("role " ++ d.name ++ " '" ++ d.binder ++ ":\n    " ++ outNamePrefix d.out ++
    "our " ++ d.receiver ++ "." ++ d.method ++ ": () -> str").toList ++ "\n".toList ++ tail) = _
  have endline : ": () -> str".toList ++ ("\n".toList ++ tail) = ": () -> str\n".toList ++ tail := rfl
  simp only [String.toList_append,List.append_assoc, start_role, scanRole, endline]
  scan_finish
  rw [scan_out_name_before_method] <;> try assumption
  scan_finish

def LexWhere (w : Where) : Prop :=
  word w.inputBinder = true ∧ word w.role = true ∧ word w.outName = true ∧ rhsWord w.expected

def LexOutput (o : Output) : Prop := word o.name = true ∧ rhsWord o.rhs

def LexImpl (d : Impl) : Prop :=
  word d.role = true ∧ LexHead d.head ∧
    (∀ w, d.whereClause = some w → LexWhere w) ∧
    (∀ o, d.output = some o → LexOutput o) ∧
    word d.receiver = true ∧ word d.method = true ∧ word d.arg = true ∧
    d.body.toList.all inBody = true

theorem scan_where_prefix {d : Impl} {tail : Input}
    (ok : ∀ w, d.whereClause = some w → LexWhere w)
    (nothere : (tail.head? == some 'w') = false) :
    scanWhere ((implWherePrefix d).toList ++ tail) = some (d.whereClause,tail) := by
  cases h : d.whereClause with
  | none =>
    rw [implWherePrefix,h]
    change scanWhere tail = _
    unfold scanWhere
    rw [nothere]
    rfl
  | some w =>
    obtain ⟨hb,hr,hn,ht⟩ := ok w h
    rw [implWherePrefix,h]
    simp only [whereText,String.toList_append,List.append_assoc,scanWhere]
    have merge : ")".toList ++ ("\n    ".toList ++ tail) = ")\n    ".toList ++ tail := rfl
    rw [merge]
    have pref (t : Input) : (("where '".toList ++ t).head? == some 'w') = true := rfl
    rw [pref]
    simp only [ite_true]
    scan_finish

theorem scan_out_prefix {d : Impl} {tail : Input}
    (ok : ∀ o, d.output = some o → LexOutput o)
    (nothere : (tail.head? == some 't') = false) :
    scanOut ((implOutPrefix d).toList ++ tail) = some (d.output,tail) := by
  cases h : d.output with
  | none =>
    rw [implOutPrefix,h]
    change scanOut tail = _
    unfold scanOut
    rw [nothere]
    rfl
  | some o =>
    obtain ⟨hn,ht⟩ := ok o h
    rw [implOutPrefix,h]
    simp only [outputText,String.toList_append,List.append_assoc,scanOut]
    have pref : (("type ".toList ++ (o.name.toList ++
      (" = ".toList ++ (o.rhs.spell.toList ++ ("\n    ".toList ++ tail))))).head? ==
      some 't') = true := rfl
    rw [pref]
    simp only [ite_true]
    scan_finish

theorem scan_impl_row {d : Impl} (ok : LexImpl d) : ReadsRow (.impl d) := by
  obtain ⟨hn,hh,hw,ho,hr,hm,ha,hb⟩ := ok
  intro tail
  have noOutWhere : (((implOutPrefix d).toList ++ ("our ".toList ++
      (d.receiver.toList ++ (".".toList ++ (d.method.toList ++ (" ".toList ++
      (d.arg.toList ++ (" = ".toList ++ ((quoted d.body).toList ++ ("\n".toList ++ tail)))))))))).head?
      == some 'w') = false := by
    unfold implOutPrefix
    cases d.output
    · rfl
    · simp only [outputText,String.toList_append,List.append_assoc]
      rfl
  simp only [String.toList_append,List.append_assoc, WrittenRow,Stmt.spell,implLead,bodyLead,start_impl,scanImpl]
  scan_finish
  rw [scan_where_prefix] <;> try (first | assumption | rfl)
  scan_finish
  rw [scan_out_prefix] <;> try (first | assumption | rfl)
  scan_finish

def LexOperand : Operand → Prop
  | .variant n t => word n = true ∧ word t = true
  | .recCall n _ => word n = true

theorem scan_operand_spelling {o : Operand} {tail : Input} (ok : LexOperand o)
    (hw : stops inWord tail) (hd : stops Char.isDigit tail) :
    scanOperand ((operandText o).toList ++ tail) = some (o,tail) := by
  cases o with
  | variant n t =>
    obtain ⟨hn,ht⟩ := ok
    unfold operandText scanOperand
    have hb (xs : Input) : (("::".toList ++ xs).head? == some ':') = true := rfl
    simp only [String.toList_append,List.append_assoc]
    scan_finish
    all_goals
      try rw [hb]
      try simp only [ite_true]
      scan_finish
  | recCall n v =>
    change word n = true at ok
    unfold operandText scanOperand
    have hb (xs : Input) : ((" ".toList ++ xs).head? == some ':') = false := rfl
    simp only [String.toList_append,List.append_assoc]
    scan_finish
    all_goals
      try rw [hb]
      try simp only [Bool.false_eq_true,ite_false]
      scan_finish

def LexRec (d : Rec) : Prop :=
  word d.name = true ∧ word d.param = true ∧ word d.field = true ∧
    word d.callee = true ∧ word d.arg = true

theorem scan_rec_row {d : Rec} (ok : LexRec d) : ReadsRow (.recursive d) := by
  obtain ⟨hn,hp,hf,hc,ha⟩ := ok
  intro tail
  have endline : "}".toList ++ ("\n".toList ++ tail) = "}\n".toList ++ tail := rfl
  simp only [String.toList_append,List.append_assoc, WrittenRow, Stmt.spell, start_my, scanMy, endline]
  scan_finish

def LexCall (d : Call) : Prop :=
  word d.binding = true ∧ LexOperand d.operand ∧ word d.method = true

theorem scan_call_row {d : Call} (ok : LexCall d) : ReadsRow (.call d) := by
  obtain ⟨hn,ho,hm⟩ := ok
  intro tail
  have hb (xs : Input) : ((" = [".toList ++ xs).head? == some '(') = false := rfl
  have endline : " ()".toList ++ ("\n".toList ++ tail) = " ()\n".toList ++ tail := rfl
  simp only [String.toList_append,List.append_assoc, WrittenRow, Stmt.spell, start_my, scanMy, endline]
  scan_finish
  all_goals
    try rw [hb]
    try simp only [Bool.false_eq_true, ite_false]
    rw [scan_operand_spelling] <;> try (first | assumption | rfl)
    scan_finish

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
