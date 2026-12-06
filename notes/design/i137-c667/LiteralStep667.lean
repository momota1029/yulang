import FormatOwner667

namespace Dots.I137.C667.Quotes
open Dots.I137.C666.DocJudge

inductive StepKind where
  | advance | closed | eof | invalidEscape | missingFormatOpen | handoffCode | budget
  deriving DecidableEq, Repr

structure LiteralStep where
  owned : List Char
  rest : List Char
  kind : StepKind
  deriving DecidableEq, Repr

def escStep (m : Mode) (src : List Char) : LiteralStep :=
  match src with
  | 'u'::'{'::tail =>
    let u := unicodeBody m tail
    let good := !u.missingHex && !u.missingClose && u.malformed.isEmpty
    ⟨['\\','u','{']++u.hex++u.malformed++u.brace,u.rest,
      if good then .advance else .invalidEscape⟩
  | s =>
    match escapeEntry m s with
    | .simple _ _ => ⟨'\\'::s.take 1,s.drop 1,.advance⟩
    | _ => ⟨['\\'],s,.invalidEscape⟩

def formatStep (src : List Char) : LiteralStep :=
  let f := splitFormat src
  if f.brace.isEmpty then ⟨'%'::f.rawText,f.body,.missingFormatOpen⟩
  else match f.body with
    | '}'::after => ⟨'%'::(f.rawText++f.brace++['}']),after,.advance⟩
    | _ => ⟨'%'::(f.rawText++f.brace),f.body,.handoffCode⟩

/-- Only the chosen string's local lexical pieces are recognized. For a
code child the empty brace pair is the only synthetic closed control;
anything else is handed off, not provisionally skipped as opaque text. -/
def literalStep (m : Mode) (input : List Char) : LiteralStep :=
  match input with
  | [] => ⟨[],[],.eof⟩
  | c::cs =>
    if quote c then
      match acceptedClose m (quoteRun input) with
      | some n => ⟨input.take n,input.drop n,.closed⟩
      | none => ⟨input.take (quoteRun input),input.drop (quoteRun input),.advance⟩
    else if c = '\\' then escStep m cs
    else if c = '%' then formatStep cs
    else ⟨[c],cs,.advance⟩

theorem esc_partition (m : Mode) (s : List Char) :
    (escStep m s).owned ++ (escStep m s).rest = '\\'::s := by
  unfold escStep
  split
  · rename_i tail
    have agreed := unicode_reconstruction m tail
    have p := congrArg (fun s => ['\\','u','{']++s) agreed
    simpa [List.append_assoc] using p
  · split
    · exact congrArg (List.cons '\\') (List.take_append_drop 1 s)
    · rfl

theorem format_step_partition (s : List Char) :
    (formatStep s).owned ++ (formatStep s).rest = '%'::s := by
  have p := format_partition s
  unfold formatStep
  dsimp
  split
  · rename_i h
    have e := List.isEmpty_iff.mp h
    simpa [e,List.append_assoc] using p
  · split
    · rename_i tail eq
      simp only [List.cons_append]
      apply congrArg (List.cons '%')
      simp only [List.append_assoc] at p ⊢
      rw [eq] at p
      exact p
    · simpa [List.append_assoc] using p

theorem literal_step_partition (m : Mode) (input : List Char) :
    (literalStep m input).owned ++ (literalStep m input).rest = input := by
  cases input with
  | nil => rfl
  | cons c cs =>
    by_cases q : quote c = true
    · cases a : acceptedClose m (quoteRun (c::cs)) <;>
        simp [literalStep,q,a,List.take_append_drop]
    · simp only [literalStep,ite_eq_right q]
      by_cases back : c = '\\'
      · simp only [back]
        exact esc_partition m cs
      · rw [ite_eq_right back]
        by_cases pct : c = '%'
        · simp only [pct]
          exact format_step_partition cs
        · simp [pct]

theorem escape_consumes_lead (m : Mode) (s : List Char) : (escStep m s).owned ≠ [] := by
  unfold escStep
  split
  · simp
  · split <;> simp

theorem format_consumes_lead (s : List Char) : (formatStep s).owned ≠ [] := by
  unfold formatStep
  dsimp
  split
  · simp
  · split <;> simp

theorem literal_advance_consumes (m : Mode) (s : List Char)
    (h : (literalStep m s).kind = .advance) : (literalStep m s).owned ≠ [] := by
  cases s with
  | nil => simp [literalStep] at h
  | cons c cs =>
    by_cases q : quote c = true
    · cases a : acceptedClose m (quoteRun (c::cs)) with
      | some k => simp [literalStep,q,a] at h
      | none =>
        have hz := quote_head_width_pos c cs q
        cases ww : quoteRun (c::cs) with
        | zero => omega
        | succ n =>
          rw [literalStep,ite_eq_left q,a,ww]
          simp
    · simp only [literalStep,ite_eq_right q]
      by_cases back : c = '\\'
      · rw [ite_eq_left back]
        exact escape_consumes_lead m cs
      · rw [ite_eq_right back]
        by_cases pct : c = '%'
        · rw [ite_eq_left pct]
          exact format_consumes_lead cs
        · simp [pct]

theorem literal_advance_shrinks (m : Mode) (s : List Char)
    (h : (literalStep m s).kind = .advance) : (literalStep m s).rest.length < s.length := by
  have e := congrArg List.length (literal_step_partition m s)
  have consumed := literal_advance_consumes m s h
  have p : 0 < (literalStep m s).owned.length := List.length_pos_iff.mpr consumed
  simp only [List.length_append] at e
  omega

theorem known_code_other_than_empty_hands_off (s : List Char)
    (b : (splitFormat s).brace = ['{']) (body : (splitFormat s).body = c::cs) (ne : c ≠ '}') :
    formatStep s = ⟨'%'::((splitFormat s).rawText++['{']),c::cs,.handoffCode⟩ := by
  unfold formatStep
  dsimp
  rw [b,body]
  simp [ne]

#print axioms esc_partition
#print axioms format_step_partition
#print axioms literal_step_partition
#print axioms escape_consumes_lead
#print axioms format_consumes_lead
#print axioms literal_advance_consumes
#print axioms literal_advance_shrinks
#print axioms known_code_other_than_empty_hands_off

end Dots.I137.C667.Quotes
