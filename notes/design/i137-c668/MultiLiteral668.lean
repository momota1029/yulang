import AutomaticMasks667

namespace Dots.I137.C668
open Dots.I137.C667.Mask Dots.I137.C667.Quotes Dots.I137.C666 Dots.I137.C666.DocJudge
open I137Prefix661 I137Prefix663

def exitClean (state : State) (s : List Char) : Bool :=
  readScoped s.length state s == some initial

theorem clean_chunk_exact (state : State) (s : List Char) :
    exitClean state s = true ↔ ReadsScoped state s initial := by
  simp only [exitClean,beq_iff_eq]
  exact ⟨sound,fun h => complete h s.length (by omega)⟩

def codeBeforeQuote (state : State) (s after : List Char) : Option State := do
  let st ← readScoped s.length state s
  if st.mode == .code && (readEvent st.mode '"' after).1 == .quote &&
       s.getLast? != some '~' then some st else none

def CodeAtQuote (state : State) (s after : List Char) (st : State) : Prop :=
  ReadsScoped state s st ∧ st.mode = .code ∧
    (readEvent st.mode '"' after).1 = .quote ∧ s.getLast? ≠ some '~'

theorem quote_boundary_exact (state : State) (s after : List Char) (st : State) :
    codeBeforeQuote state s after = some st ↔ CodeAtQuote state s after st := by
  constructor
  · intro eq
    unfold codeBeforeQuote at eq
    cases h : readScoped s.length state s with
    | none => simp [h] at eq
    | some t =>
      have e : (if t.mode == .code && (readEvent t.mode '"' after).1 == .quote &&
           s.getLast? != some '~' then some t else none) = some st := by
        simpa [h] using eq
      split at e
      · rename_i g
        have q := Option.some.inj e
        subst st
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at g
        exact ⟨sound h,g.1.1,g.1.2,g.2⟩
      · contradiction
  · rintro ⟨reads,mode,event,safe⟩
    have h := complete reads s.length (by omega)
    rw [mode] at event
    simp [codeBeforeQuote,h,mode,event,safe]

/-- A closed literal is an atom for the retained delimiter stack. At its
end the code state and pending outer delimiter stack are the ones seen
just before its opener. Quote counts and body recovery are the restricted
C667 model, not a claim of general parser equivalence. -/
inductive MaskTrace : State → Nat → List Char → List Range → Prop
  | tail {state base s} : s.dropWhile nonQuote = [] → ReadsScoped state s initial →
      MaskTrace state base s []
  | literal {state st base s after p zones} :
      s.dropWhile nonQuote = '"'::after →
      CodeAtQuote state (s.takeWhile nonQuote) after st →
      fromOpener ('"'::after) = some p →
      p.kind = .closed →
      0 < utf8Width p.owned →
      MaskTrace st (base + utf8Width (s.takeWhile nonQuote) + utf8Width p.owned)
        p.rest zones →
      MaskTrace state base s
        (⟨base+utf8Width (s.takeWhile nonQuote),
           base+utf8Width (s.takeWhile nonQuote)+utf8Width p.owned⟩::zones)

def masksFuel : Nat → State → Nat → List Char → Option (List Range)
  | 0, _, _, _ => none
  | fuel+1, state, base, s =>
    let before := s.takeWhile nonQuote
    match s.dropWhile nonQuote with
    | [] => if exitClean state s then some [] else none
    | '"'::after => do
      let st ← codeBeforeQuote state before after
      let p ← fromOpener ('"'::after)
      let len := utf8Width p.owned
      if p.kind == .closed && len > 0 then
        let lo := base + utf8Width before
        let zones ← masksFuel fuel st (lo+len) p.rest
        return ⟨lo,lo+len⟩::zones
      else none
    | _ => none

theorem masks_fuel_sound {fuel state base s zs}
    (h : masksFuel fuel state base s = some zs) : MaskTrace state base s zs := by
  induction fuel generalizing state base s zs with
  | zero => simp [masksFuel] at h
  | succ fuel ih =>
    unfold masksFuel at h
    cases q : s.dropWhile nonQuote with
    | nil =>
      by_cases ok : exitClean state s = true
      · simp [q,ok] at h
        subst zs
        exact .tail q ((clean_chunk_exact _ _).mp ok)
      · simp [q,ok] at h
    | cons b after =>
      by_cases ascii : b = '"'
      · subst b
        cases guard : codeBeforeQuote state (s.takeWhile nonQuote) after with
        | none => simp [q,guard] at h
        | some st =>
          cases lex : fromOpener ('"'::after) with
          | none => simp [q,guard,lex] at h
          | some p =>
            by_cases close : p.kind = .closed
            · by_cases pos : 0 < utf8Width p.owned
              · cases more : masksFuel fuel st
                  (base+utf8Width (s.takeWhile nonQuote)+utf8Width p.owned) p.rest with
                | none => simp [q,guard,lex,close,pos,more] at h
                | some rest =>
                  simp [q,guard,lex,close,pos,more] at h
                  subst zs
                  exact .literal q ((quote_boundary_exact _ _ _ _).mp guard) lex close pos (ih more)
              · simp [q,guard,lex,close,pos] at h
            · simp [q,guard,lex,close] at h
      · simp [q,ascii] at h

theorem source_split {s after : List Char}
    (q : s.dropWhile nonQuote = '"'::after) :
    s.takeWhile nonQuote ++ ('"'::after) = s := by
  rw [← q]
  exact List.takeWhile_append_dropWhile

theorem width_append (a b : List Char) : utf8Width (a++b) = utf8Width a + utf8Width b := by
  rw [← encode_width,← encode_width a,← encode_width b]
  simp [encode]

theorem literal_progress {s after : List Char} {p : LiteralStep}
    (q : s.dropWhile nonQuote = '"'::after)
    (eq : fromOpener ('"'::after) = some p) (pos : 0 < utf8Width p.owned) :
    p.rest.length < s.length := by
  have s' := source_split q
  have pr := from_opener_partition _ _ eq
  have length := congrArg List.length (show (s.takeWhile nonQuote) ++ (p.owned ++ p.rest) = s by rw [pr,s'])
  simp only [List.length_append] at length
  cases t : p.owned with
  | nil => simp [t,utf8Width] at pos
  | cons a as =>
    rw [t] at length
    simp only [List.length_cons] at length
    omega

theorem masks_fuel_complete {state base s zs} (r : MaskTrace state base s zs)
    (fuel : Nat) (enough : s.length < fuel) : masksFuel fuel state base s = some zs := by
  induction r generalizing fuel with
  | @tail state base s q ok =>
    cases fuel with
    | zero => omega
    | succ n => simp [masksFuel,q,(clean_chunk_exact _ _).mpr ok]
  | @literal state st base s after p zones q guard lex close pos _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have smaller := literal_progress q lex pos
      have recur := ih n (by omega)
      simp [masksFuel,q,(quote_boundary_exact _ _ _ _).mpr guard,lex,close,pos,recur]

theorem trace_ranges {state : State} {base : Nat} {s : List Char} {zs : List Range}
    (r : MaskTrace state base s zs) :
    (∀ z ∈ zs, base ≤ z.lo ∧ z.lo < z.hi ∧ z.hi ≤ base+utf8Width s) ∧
    zs.Pairwise (fun x y => x.hi ≤ y.lo) := by
  induction r with
  | tail => simp
  | @literal state st base s after p zones q _ lex _ pos _ ih =>
    have source : s = s.takeWhile nonQuote ++ (p.owned ++ p.rest) := by
      rw [from_opener_partition _ _ lex,source_split q]
    have width := congrArg utf8Width source
    simp only [width_append] at width
    refine ⟨?_,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|h
      · simp only
        omega
      · obtain ⟨lo,positive,hi⟩ := ih.1 z h
        exact ⟨by omega,positive,by omega⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun z h => (ih.1 z h).1,ih.2⟩

/-- Every emitted interval contains exactly its own literal bytes. -/
theorem trace_bytes {state : State} {base : Nat} {s : List Char} {zs : List Range}
    (r : MaskTrace state base s zs) :
    ∀ z ∈ zs, ∃ after p, fromOpener ('"'::after) = some p ∧ p.kind = .closed ∧
    ((encode s).drop (z.lo-base)).take (z.hi-z.lo) = encode p.owned := by
  induction r with
  | tail => simp
  | @literal state st base s after p zones q _ lex close pos prior ih =>
    have source : s = s.takeWhile nonQuote ++ (p.owned ++ p.rest) := by
      rw [from_opener_partition _ _ lex,source_split q]
    have enc : encode s = encode (s.takeWhile nonQuote) ++ (encode p.owned ++ encode p.rest) := by
      have h := congrArg encode source
      simpa [encode] using h
    intro z mem
    rcases List.mem_cons.mp mem with same|later
    · subst z
      refine ⟨after,p,lex,close,?_⟩
      rw [enc]
      simp [encode_width]
    · obtain ⟨suffix,owned,parsed,closed,right⟩ := ih z later
      refine ⟨suffix,owned,parsed,closed,?_⟩
      have offset := (trace_ranges prior).1 z later |>.1
      have eq : z.lo-base = (encode (s.takeWhile nonQuote) ++ encode p.owned).length +
        (z.lo-(base+utf8Width (s.takeWhile nonQuote)+utf8Width p.owned)) := by
        simp only [List.length_append,encode_width]
        omega
      rw [enc,← List.append_assoc,eq]
      rw [← List.drop_drop, List.drop_left]
      exact right

def multiMasks (raw : List UInt8) : Option (List Range) := do
  if !incoming raw then none else
  let (pre,line) ← TerminalWindow.parts raw
  let s ← String.fromUTF8? line.toByteArray
  if s.toByteArray.data.toList = line then masksFuel (s.toList.length+1) initial pre.length s.toList else none

def MultiWritten (raw : List UInt8) (zs : List Range) : Prop :=
  IncomingWritten raw ∧ ∃ pre line s, TerminalWindow.Shape raw pre line ∧
  String.fromUTF8? line.toByteArray = some s ∧ s.toByteArray.data.toList = line ∧
  MaskTrace initial pre.length s.toList zs

theorem multi_masks_exact (raw : List UInt8) (zs : List Range) :
    multiMasks raw = some zs ↔ MultiWritten raw zs := by
  constructor
  · intro e
    unfold multiMasks at e
    by_cases root : incoming raw = true
    · cases g : TerminalWindow.parts raw with
      | none => simp [root,g] at e
      | some pair =>
        obtain ⟨pre,line⟩ := pair
        cases d : String.fromUTF8? line.toByteArray with
        | none => simp [root,g,d] at e
        | some s =>
          by_cases p : s.toByteArray.data.toList = line
          · have r : masksFuel (s.toList.length+1) initial pre.length s.toList = some zs := by
              simpa [root,g,d,p] using e
            exact ⟨(incoming_written_exact _).mp root,pre,line,s,
              (TerminalWindow.split_written_fixture _ _ _).mp g,d,p,masks_fuel_sound r⟩
          · simp [root,g,d,p] at e
    · have f : incoming raw = false := Bool.eq_false_iff.mpr root
      simp [f] at e
  · rintro ⟨root,pre,line,s,shape,d,p,trace⟩
    have g := (TerminalWindow.split_written_fixture _ _ _).mpr shape
    have r := (incoming_written_exact _).mpr root
    have cmd := masks_fuel_complete trace (s.toList.length+1) (by omega)
    simp [multiMasks,r,g,d,p,cmd]

theorem multi_mask_global_bytes (raw : List UInt8) (zs : List Range)
    (pass : multiMasks raw = some zs) :
    zs.Pairwise (fun p q => p.hi ≤ q.lo) ∧
    ∀ z ∈ zs, ∃ after p, fromOpener ('"'::after) = some p ∧ p.kind = .closed ∧
    z.lo < z.hi ∧ z.hi < raw.length ∧
    (raw.drop z.lo).take (z.hi-z.lo) = encode p.owned := by
  obtain ⟨_,pre,line,s,shape,_,exactBytes,trace⟩ := (multi_masks_exact _ _).mp pass
  have encLine : line = encode s.toList := by
    rw [← exactBytes,← raw_bytes_are_encoded]
    rfl
  have rawEq : raw = pre ++ (encode s.toList ++ [10]) := by
    rw [shape.1,encLine,List.append_assoc]
  have bounds := trace_ranges trace
  refine ⟨bounds.2,?_⟩
  intro z hz
  obtain ⟨lo,pos,hi⟩ := bounds.1 z hz
  obtain ⟨after,p,lex,closed,cut⟩ := trace_bytes trace z hz
  refine ⟨after,p,lex,closed,pos,?_,?_⟩
  · rw [rawEq]
    simp only [List.length_append,encode_width,List.length_cons,List.length_nil]
    omega
  · have dropEq : raw.drop z.lo = (encode s.toList ++ [10]).drop (z.lo-pre.length) := by
      calc
        _ = raw.drop (pre.length+(z.lo-pre.length)) := congrArg (fun k => raw.drop k) (by omega)
        _ = _ := by rw [rawEq,← List.drop_drop,List.drop_left]
    rw [dropEq]
    have d : ((encode s.toList ++ [10]).drop (z.lo-pre.length)) =
        (encode s.toList).drop (z.lo-pre.length) ++ [10] := by
      have le : z.lo-pre.length ≤ (encode s.toList).length := by rw [encode_width]; omega
      simp [List.drop_append,Nat.sub_eq_zero_of_le le]
    rw [d,List.take_append_of_le_length]
    · exact cut
    · simp only [List.length_drop,encode_width]
      omega

#print axioms clean_chunk_exact
#print axioms quote_boundary_exact
#print axioms masks_fuel_sound
#print axioms literal_progress
#print axioms masks_fuel_complete
#print axioms trace_ranges
#print axioms trace_bytes
#print axioms multi_masks_exact
#print axioms multi_mask_global_bytes

end Dots.I137.C668
