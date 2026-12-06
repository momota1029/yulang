import IncomingScope667

namespace Dots.I137.C667.Mask
open Dots.I137.C666 I137Prefix661 I137Prefix663
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def nonQuote (c : Char) : Bool := !quote c

def priorQuoteCode (before : List Char) (after : List Char) : Bool :=
  match readScoped before.length initial before with
  | none => false
  | some q => q.mode == .code && (readEvent q.mode '"' after).1 == .quote

/-- A narrow source-to-mask route. The first ASCII quote on the original
terminal line must occur after a conservative code traversal; an opener
inside a block, plain comment, format or unmodeled region is not certified.
It does not search for later quote candidates after a refused first one. -/
def firstPlainMask (raw : List UInt8) : Option Range :=
  if incoming raw then do
    let (prev,line) ← TerminalWindow.parts raw
    let text ← String.fromUTF8? line.toByteArray
    if text.toUTF8.data.toList = line then
      let before := text.toList.takeWhile nonQuote
      let remaining := text.toList.dropWhile nonQuote
      match remaining with
      | '"'::after =>
        if priorQuoteCode before after then
          completeLiteralRange (prev.length + utf8Width before) (String.ofList remaining)
        else none
      | _ => none
    else none
  else none

theorem prior_quote_guard_exact (before after : List Char) :
    priorQuoteCode before after = true ↔
    ∃ state, ReadsScoped initial before state ∧ state.mode = .code ∧
      (readEvent state.mode '"' after).1 = .quote := by
  unfold priorQuoteCode
  cases h : readScoped before.length initial before with
  | none =>
    constructor
    · simp
    · rintro ⟨q,read,_,_⟩
      have e := complete read before.length (by omega)
      rw [h] at e
      contradiction
  | some q =>
    constructor
    · intro pass
      simp only [Bool.and_eq_true,beq_iff_eq] at pass
      exact ⟨q,sound h,pass.1,pass.2⟩
    · rintro ⟨t,read,code,event⟩
      have e := complete read before.length (by omega)
      rw [h] at e
      cases e
      simp [code]
      simpa [code] using event

def SourceMaskWritten (raw : List UInt8) (r : Range) : Prop :=
  IncomingWritten raw ∧ ∃ prev line text before after state,
    TerminalWindow.Shape raw prev line ∧
    String.fromUTF8? line.toByteArray = some text ∧
    text.toUTF8.data.toList = line ∧
    before = text.toList.takeWhile nonQuote ∧
    text.toList.dropWhile nonQuote = '"'::after ∧ ReadsScoped initial before state ∧
    state.mode = .code ∧ (readEvent state.mode '"' after).1 = .quote ∧
    (∃ p, fromOpener ('"'::after) = some p ∧ p.kind = .closed ∧
      r = ⟨prev.length+utf8Width before,prev.length+utf8Width before+utf8Width p.owned⟩)

theorem complete_range_iff (start : Nat) (s : List Char) (r : Range) :
    completeLiteralRange start (String.ofList s) = some r ↔
      ∃ p, fromOpener s = some p ∧ p.kind = .closed ∧ r = ⟨start,start+utf8Width p.owned⟩ := by
  constructor
  · intro h
    obtain ⟨p,op,close,e⟩ := complete_literal_requires_clean_result _ _ _ h
    exact ⟨p,by simpa using op,close,e⟩
  · rintro ⟨p,op,close,rfl⟩
    simp [completeLiteralRange,op,close]

theorem first_mask_exact (raw : List UInt8) (r : Range) :
    firstPlainMask raw = some r ↔ SourceMaskWritten raw r := by
  constructor
  · intro h
    unfold firstPlainMask at h
    split at h
    · rename_i root
      cases e : TerminalWindow.parts raw with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨pre,line⟩ := pair
        cases dec : String.fromUTF8? line.toByteArray with
        | none => simp [e,dec] at h
        | some text =>
          rw [e] at h
          dsimp at h
          rw [dec] at h
          dsimp at h
          split at h
          · rename_i equal
            split at h
            · rename_i unused after suffix
              split at h
              · rename_i lexical
                have lex := (prior_quote_guard_exact _ _).mp lexical
                obtain ⟨s,prior,code,event⟩ := lex
                rw [suffix] at h
                have ranges := (complete_range_iff _ _ _).mp h
                refine ⟨(incoming_written_exact _).mp root,pre,line,text,_,
                  after,s,(TerminalWindow.split_written_fixture _ _ _).mp e,dec,equal,
                    rfl,suffix,prior,code,event,ranges⟩
              · contradiction
            · contradiction
          · contradiction
    · contradiction
  · rintro ⟨root,pre,line,text,before,after,state,sh,dec,bytes,rfl,q,prior,mode,event,ranges⟩
    have e := (TerminalWindow.split_written_fixture _ _ _).mpr sh
    have guard := (prior_quote_guard_exact _ _).mpr ⟨state,prior,mode,event⟩
    have asc : text.toByteArray.data.toList = line := bytes
    have reach := (complete_range_iff _ _ _).mpr ranges
    have h := (incoming_written_exact _).mpr root
    simpa [firstPlainMask,h,e,dec,asc,q,guard] using reach

theorem first_mask_owns_exact_global_bytes (raw : List UInt8) (r : Range)
    (h : firstPlainMask raw = some r) :
    ∃ p : LiteralStep, p.kind = .closed ∧
      (raw.drop r.lo).take (r.hi-r.lo) = encode p.owned := by
  obtain ⟨inc,pre,line,text,before,after,state,shape,decoded,bytes,b,t,lex,kind,e,p,op,cl,eq⟩ :=
    (first_mask_exact raw r).mp h
  have part : before ++ ('"'::after) = text.toList := by
    have e := List.takeWhile_append_dropWhile (l:=text.toList) (p:=nonQuote)
    rw [← b,t] at e
    exact e
  have encodedLine : line = encode before ++ encode ('"'::after) := by
    rw [← bytes,raw_bytes_are_encoded,← part]
    simp [encode]
  have actual : raw = (pre++encode before) ++ encode ('"'::after) ++ [10] := by
    rw [shape.1,encodedLine]
    simp [List.append_assoc]
  refine ⟨p,cl,?_⟩
  rw [eq]
  have width : pre.length + utf8Width before = (pre++encode before).length := by
    rw [List.length_append,encode_width]
  have endDiff : pre.length + utf8Width before + utf8Width p.owned -
     (pre.length + utf8Width before) = utf8Width p.owned := by omega
  change (raw.drop (pre.length+utf8Width before)).take
    (pre.length+utf8Width before+utf8Width p.owned-(pre.length+utf8Width before)) = _
  rw [endDiff,actual,width]
  have preserved := from_opener_partition _ _ op
  have parts : encode ('"'::after) = encode p.owned ++ encode p.rest := by
    have bp := congrArg encode preserved
    simpa [encode] using bp.symm
  rw [parts,← encode_width]
  simp [List.append_assoc]

#print axioms prior_quote_guard_exact
#print axioms complete_range_iff
#print axioms first_mask_exact
#print axioms first_mask_owns_exact_global_bytes

end Dots.I137.C667.Mask
