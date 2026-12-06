import BlockTape668
import MultiWindow668

namespace Dots.I137.C668
open I137Prefix661 I137Prefix663
open Dots.I137.C666.DocJudge Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C667.Quotes

inductive OpaqueKind where
  | quote | block
  deriving DecidableEq, Repr

structure TapeStep where
  owned : List Char
  tail : List Char
  stack : List Char
  opaqueKind : Option OpaqueKind
  deriving DecidableEq, Repr

def codeEvent : Event → Bool
  | .plain | .push _ | .pop _ => true
  | _ => false

/-- Processing begins at the next raw character, with the current delimiter
stack. The Rust-model comment and literal body branches run only after the
actual leading characters have selected a branch. -/
def tapeStep (stack : List Char) : List Char → Option TapeStep
  | [] => none
  | c::s =>
    if !admitted .code c s then none else
    let (ev,suffix) := readEvent .code c s
    if ev == .blockOpen then do
      let (a,b) ← completeBlock (c::s)
      return ⟨a,b,stack,some .block⟩
    else if ev == .quote then do
      let p ← fromOpener (c::s)
      if p.kind == .closed && utf8Width p.owned > 0 then
        some ⟨p.owned,p.rest,stack,some .quote⟩
      else none
    else if codeEvent ev && suffix == s then do
      let step ← update ⟨.code,stack⟩ ev
      if step.mode == .code then
        some ⟨[c],s,step.closes,none⟩
      else none
    else none

inductive Edge (stack : List Char) : List Char → TapeStep → Prop
  | block {c s a b rs} : admitted .code c s = true →
      readEvent .code c s = (.blockOpen,rs) →
      BlockWritten (c::s) a b →
      Edge stack (c::s) ⟨a,b,stack,some .block⟩
  | quote {c s p rs} : admitted .code c s = true →
      readEvent .code c s = (.quote,rs) →
      fromOpener (c::s) = some p → p.kind = .closed → 0 < utf8Width p.owned →
      Edge stack (c::s) ⟨p.owned,p.rest,stack,some .quote⟩
  | code {c s ev next} : admitted .code c s = true →
      readEvent .code c s = (ev,s) → codeEvent ev = true →
      LexStep ⟨.code,stack⟩ ev ⟨.code,next⟩ →
      Edge stack (c::s) ⟨[c],s,next,none⟩

theorem tape_step_sound {stack src t} (h : tapeStep stack src = some t) :
    Edge stack src t := by
  cases src with
  | nil => simp [tapeStep] at h
  | cons c s =>
    unfold tapeStep at h
    by_cases allow : admitted .code c s = true
    · cases lex : readEvent .code c s with
      | mk ev suffix =>
        by_cases block : ev = .blockOpen
        · subst ev
          cases r : completeBlock (c::s) with
          | none => simp [allow,lex,r] at h
          | some parts =>
            obtain ⟨a,b⟩ := parts
            have eq : TapeStep.mk a b stack (some .block) = t := by simpa [allow,lex,r] using h
            subst t
            exact .block allow lex ((complete_block_exact _ _ _).mp r)
        · by_cases quote : ev = .quote
          · subst ev
            cases r : fromOpener (c::s) with
            | none => simp [allow,lex,block,r] at h
            | some p =>
              by_cases closed : p.kind = .closed
              · by_cases pos : 0 < utf8Width p.owned
                · have eq : TapeStep.mk p.owned p.rest stack (some .quote) = t := by
                    simpa [allow,lex,block,r,closed,pos] using h
                  subst t
                  exact .quote allow lex r closed pos
                · simp [allow,lex,block,r,closed,pos] at h
              · simp [allow,lex,block,r,closed] at h
          · by_cases other : codeEvent ev = true
            · by_cases tail : suffix = s
              · subst suffix
                cases up : update ⟨.code,stack⟩ ev with
                | none => simp [allow,lex,block,quote,other,up] at h
                | some st =>
                  obtain ⟨mode,next⟩ := st
                  by_cases exactMode : mode = .code
                  · subst mode
                    have eq : TapeStep.mk [c] s next none = t := by
                      simpa [allow,lex,block,quote,other,up] using h
                    subst t
                    exact .code allow lex other (update_to_step up)
                  · simp [allow,lex,block,quote,other,up,exactMode] at h
              · simp [allow,lex,block,quote,tail] at h
            · simp [allow,lex,block,quote,other] at h
    · have no : admitted .code c s = false := Bool.eq_false_iff.mpr allow
      simp [no] at h

theorem tape_step_complete {stack src t} (h : Edge stack src t) :
    tapeStep stack src = some t := by
  cases h with
  | block allow lex rel =>
    have p := (complete_block_exact _ _ _).mpr rel
    simp [tapeStep,allow,lex,p]
  | quote allow lex r closed pos =>
    simp [tapeStep,allow,lex,r,closed,pos]
  | @code c s e next allow lex tag step =>
    have b : e ≠ .blockOpen := by intro eq; subst e; contradiction
    have q : e ≠ .quote := by intro eq; subst e; contradiction
    simp [tapeStep,allow,lex,b,q,tag,step_to_update step]

theorem tape_edge_partition {stack src t} (h : Edge stack src t) :
    t.owned ++ t.tail = src ∧ 0 < utf8Width t.owned ∧ t.tail.length < src.length := by
  have positive {s} (nonempty : s ≠ []) : 0 < utf8Width s := by
    cases s with
    | nil => contradiction
    | cons c s =>
      have h := char_encoding_nonempty c
      rw [← encode_width]
      change 0 < (String.utf8EncodeChar c ++ encode s).length
      cases e : String.utf8EncodeChar c with
      | nil => exact False.elim (h e)
      | cons a as => simp
  have finish {src a b : List Char} (h : a++b=src) (p : a ≠ []) :
      a++b=src ∧ 0<utf8Width a ∧ b.length<src.length := by
    refine ⟨h,positive p,?_⟩
    rw [← h,List.length_append]
    cases a with
    | nil => contradiction
    | cons _ _ => simp
  cases h with
  | block _ _ rel =>
    have h := complete_block_partition _ _ _ ((complete_block_exact _ _ _).mpr rel)
    exact finish h.1 (by intro e; dsimp at e; rw [e] at h; simp at h)
  | quote _ _ lex _ pos =>
    exact finish (from_opener_partition _ _ lex) (by intro e; dsimp at e; rw [e] at pos; simp [utf8Width] at pos)
  | code _ _ _ _ => exact finish rfl (by simp)

structure Zone where
  kind : OpaqueKind
  range : Range
  deriving DecidableEq, Repr

def addZone (base : Nat) (t : TapeStep) (zs : List Zone) : List Zone :=
  match t.opaqueKind with
  | none => zs
  | some k => ⟨k,⟨base,base+utf8Width t.owned⟩⟩::zs

inductive Tape : List Char → Nat → List Char → List Zone → Prop
  | done (base) : Tape [] base [] []
  | next {stack base src step rest} :
      Edge stack src step →
      Tape step.stack (base+utf8Width step.owned) step.tail rest →
      Tape stack base src (addZone base step rest)

def tapeFuel : Nat → List Char → Nat → List Char → Option (List Zone)
  | 0,_,_,_ => none
  | f+1, stack, base, src =>
    if src.isEmpty then
      if stack.isEmpty then some [] else none
    else do
      let t ← tapeStep stack src
      let zs ← tapeFuel f t.stack (base+utf8Width t.owned) t.tail
      return addZone base t zs

theorem tape_fuel_sound {fuel stack base src zs}
    (h : tapeFuel fuel stack base src = some zs) : Tape stack base src zs := by
  induction fuel generalizing stack base src zs with
  | zero => simp [tapeFuel] at h
  | succ f ih =>
    cases src with
    | nil =>
      cases stack with
      | nil =>
        have e : zs = [] := by simpa [tapeFuel,eq_comm] using h
        subst zs
        exact .done _
      | cons a b => simp [tapeFuel] at h
    | cons c s =>
      cases e : tapeStep stack (c::s) with
      | none => simp [tapeFuel,e] at h
      | some t =>
        cases more : tapeFuel f t.stack (base+utf8Width t.owned) t.tail with
        | none => simp [tapeFuel,e,more] at h
        | some rest =>
          have eq : addZone base t rest = zs := by simpa [tapeFuel,e,more] using h
          subst zs
          exact .next (tape_step_sound e) (ih more)

theorem tape_fuel_complete {stack base src zs} (h : Tape stack base src zs)
    (fuel : Nat) (n : src.length < fuel) : tapeFuel fuel stack base src = some zs := by
  induction h generalizing fuel with
  | done base =>
    cases fuel with
    | zero => simp at n
    | succ f => rfl
  | @next stack base src t rest edge _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have parts := tape_edge_partition edge
      have cont := ih f (by omega)
      have inop := tape_step_complete edge
      cases src with
      | nil => simp at parts
      | cons c s => simp [tapeFuel,inop,cont]

theorem tape_exact (stack : List Char) (base : Nat) (src : List Char) (zs : List Zone) :
    tapeFuel (src.length+1) stack base src = some zs ↔ Tape stack base src zs :=
  ⟨tape_fuel_sound,fun h => tape_fuel_complete h _ (by omega)⟩

#print axioms tape_step_sound
#print axioms tape_step_complete
#print axioms tape_edge_partition
#print axioms tape_fuel_sound
#print axioms tape_fuel_complete
#print axioms tape_exact


theorem tape_zone_ranges {stack : List Char} {base : Nat} {src : List Char} {zs : List Zone}
    (trace : Tape stack base src zs) :
    (∀ z ∈ zs, base ≤ z.range.lo ∧ z.range.lo < z.range.hi ∧
      z.range.hi ≤ base+utf8Width src) ∧
    zs.Pairwise (fun a b => a.range.hi ≤ b.range.lo) := by
  induction trace with
  | done => simp
  | @next stack base src t tail edge _ ih =>
    have chunk := tape_edge_partition edge
    have e := congrArg utf8Width chunk.1
    rw [width_append] at e
    unfold addZone
    cases kind : t.opaqueKind with
    | none =>
      refine ⟨?_,ih.2⟩
      intro z h
      obtain ⟨lo,pos,hi⟩ := ih.1 z h
      exact ⟨by omega,pos,by omega⟩
    | some k =>
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun z h => (ih.1 z h).1,ih.2⟩⟩
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · simp only
        constructor
        · omega
        · exact ⟨by omega,by omega⟩
      · obtain ⟨lo,pos,hi⟩ := ih.1 z h
        exact ⟨by omega,pos,by omega⟩

theorem zone_has_own_edge {stack : List Char} {base : Nat} {src : List Char} {zs : List Zone}
    (trace : Tape stack base src zs) :
    ∀ z ∈ zs, ∃ pre written st step,
      src = pre ++ written ∧ Edge st written step ∧
      step.opaqueKind = some z.kind ∧
      z.range = ⟨base+utf8Width pre,base+utf8Width pre+utf8Width step.owned⟩ := by
  induction trace with
  | done => simp
  | @next stack base src t tail edge _ ih =>
    have chunk := (tape_edge_partition edge).1
    have shift {z} (h : z ∈ tail) :
        ∃ pre written st step, src = pre ++ written ∧ Edge st written step ∧
          step.opaqueKind = some z.kind ∧
          z.range = ⟨base+utf8Width pre,base+utf8Width pre+utf8Width step.owned⟩ := by
      obtain ⟨pre,written,st,step,d,ag,k,r⟩ := ih z h
      exact ⟨t.owned++pre,written,st,step,by rw [List.append_assoc,← d,chunk],ag,k,
        by simpa [width_append,Nat.add_assoc] using r⟩
    unfold addZone
    cases tk : t.opaqueKind with
    | none => exact fun z h => shift h
    | some k =>
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨[],src,stack,t,rfl,edge,tk,by simp [utf8Width]⟩
      · exact shift h

def maskTape (raw : List UInt8) : Option (List Zone) := do
  if !incoming raw then none else
  let (pre,line) ← TerminalWindow.parts raw
  let s ← String.fromUTF8? line.toByteArray
  if s.toByteArray.data.toList = line then tapeFuel (s.toList.length+1) [] pre.length s.toList else none

def TapeWritten (raw : List UInt8) (zs : List Zone) : Prop :=
  IncomingWritten raw ∧ ∃ pre line s, TerminalWindow.Shape raw pre line ∧
  String.fromUTF8? line.toByteArray = some s ∧ s.toByteArray.data.toList = line ∧
  Tape [] pre.length s.toList zs

theorem mask_tape_exact (raw : List UInt8) (zs : List Zone) :
    maskTape raw = some zs ↔ TapeWritten raw zs := by
  constructor
  · intro e
    unfold maskTape at e
    by_cases root : incoming raw = true
    · cases g : TerminalWindow.parts raw with
      | none => simp [root,g] at e
      | some pair =>
        obtain ⟨pre,line⟩ := pair
        cases d : String.fromUTF8? line.toByteArray with
        | none => simp [root,g,d] at e
        | some s =>
          by_cases p : s.toByteArray.data.toList = line
          · have r : tapeFuel (s.toList.length+1) [] pre.length s.toList = some zs := by
              simpa [root,g,d,p] using e
            exact ⟨(incoming_written_exact _).mp root,pre,line,s,
              (TerminalWindow.split_written_fixture _ _ _).mp g,d,p,tape_fuel_sound r⟩
          · simp [root,g,d,p] at e
    · have f : incoming raw = false := Bool.eq_false_iff.mpr root
      simp [f] at e
  · rintro ⟨root,pre,line,s,shape,d,p,trace⟩
    have g := (TerminalWindow.split_written_fixture _ _ _).mpr shape
    have r := (incoming_written_exact _).mpr root
    have cmd := (tape_exact _ _ _ _).mpr trace
    simp [maskTape,r,g,d,p,cmd]

theorem each_mask_from_original_path (raw : List UInt8) (zs : List Zone)
    (h : maskTape raw = some zs) :
    zs.Pairwise (fun a b => a.range.hi ≤ b.range.lo) ∧
    ∀ z ∈ zs, ∃ filePrefix charPrefix written st edge,
      Edge st written edge ∧ edge.opaqueKind = some z.kind ∧
      raw = filePrefix ++ encode (charPrefix ++ written) ++ [10] ∧
      z.range.lo = filePrefix.length+utf8Width charPrefix ∧
      z.range.hi = z.range.lo+utf8Width edge.owned ∧
      (raw.drop z.range.lo).take (z.range.hi-z.range.lo) = encode edge.owned := by
  obtain ⟨_,pre,line,s,shape,_,same,trace⟩ := (mask_tape_exact _ _).mp h
  have encLine : line = encode s.toList := by
    rw [← same,← raw_bytes_are_encoded]
    rfl
  refine ⟨(tape_zone_ranges trace).2,?_⟩
  intro z member
  obtain ⟨cp,w,st,edge,split,read,kind,eq⟩ := zone_has_own_edge trace z member
  have rawEq : raw = pre ++ encode (cp++w) ++ [10] := by rw [shape.1,encLine,← split]
  refine ⟨pre,cp,w,st,edge,read,kind,rawEq,by rw [eq],by rw [eq],?_⟩
  have own := (tape_edge_partition read).1
  have encoded : encode (cp++w) = encode cp ++ encode edge.owned ++ encode edge.tail := by
    rw [← own]
    simp [encode,List.append_assoc]
  rw [rawEq,encoded,eq]
  have e : pre ++ (encode cp ++ encode edge.owned ++ encode edge.tail) ++ [10] =
      (pre ++ encode cp) ++ (encode edge.owned ++ (encode edge.tail ++ [10])) := by
    simp [List.append_assoc]
  rw [e]
  have lo : pre.length + utf8Width cp = (pre ++ encode cp).length := by
    simp [encode_width]
  have hi : pre.length + utf8Width cp + utf8Width edge.owned -
      (pre.length + utf8Width cp) = (encode edge.owned).length := by
    rw [encode_width]
    omega
  simp only
  rw [hi,lo]
  simp

#print axioms tape_zone_ranges
#print axioms zone_has_own_edge
#print axioms mask_tape_exact
#print axioms each_mask_from_original_path

end Dots.I137.C668
