import ByteSpans661
import Yulang.I137C662Observer

namespace I137Terminal661

/-- Attach the known raw spelling of non-gap tokens; gap widths come
from the original run of horizontal characters, not a pretty printer. -/
def fixedSpelling662 : Token → List Char
  | .word w => w.toList
  | .gap => []
  | .path => [':',':']
  | .arrow => ['-','>']
  | .p c => [c]
  | .literal body => '"' :: (body.toList ++ ['"'])

def attach662 : List Token → List Char → Option (List SpellingPiece)
  | [], [] => some []
  | [], _::_ => none
  | .gap :: ts, cs =>
    let run := cs.takeWhile horizontal
    if run.isEmpty then none else
      (attach662 ts (cs.dropWhile horizontal)).map (⟨.gap,run⟩ :: ·)
  | t :: ts, cs =>
    let spelling := fixedSpelling662 t
    if cs.take spelling.length = spelling then
      (attach662 ts (cs.drop spelling.length)).map (⟨t,spelling⟩ :: ·)
    else none

private theorem fixed_attach (t : Token) (notGap : t ≠ .gap)
    (tail : List Char) (ts : List Token) (tape : List SpellingPiece)
    (h : attach662 ts tail = some tape) :
    attach662 (t::ts) (fixedSpelling662 t ++ tail) =
      some (⟨t,fixedSpelling662 t⟩ :: tape) := by
  cases t <;> simp_all [attach662]

private theorem prepend_spelling (p : SpellingPiece) (tape : List SpellingPiece)
    (all : ∀ y ∈ tape, Spelled y) (hp : Spelled p) :
    ∀ y ∈ p :: tape, Spelled y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hp
  · exact all _ hy

/-- For every original line accepted by the independent lexer, attaching
spans returns tokens with the same ordering and reconstructs *all* raw
characters (including every copy of a horizontal whitespace character). -/
theorem attach_exact_for_lexed {cs : List Char} {ts : List Token} (lx : Lexed cs ts) :
    ∃ tape, attach662 ts cs = some tape ∧ tape.map tokenOf = ts ∧
      tape.flatMap (·.chars) = cs ∧ ∀ t ∈ tape, Spelled t := by
  induction lx with
  | empty => exact ⟨[], rfl, rfl, rfl, by simp⟩
  | @word c chunk tail ts _ _ _ ih =>
    obtain ⟨tape,run,mt,raw,all⟩ := ih
    let t : Token := .word (String.ofList (c::chunk))
    let p : SpellingPiece := ⟨t,c::chunk⟩
    have fixed := fixed_attach t (by simp [t]) tail ts tape run
    simp only [fixedSpelling662,t,String.toList_ofList,List.cons_append] at fixed
    exact ⟨p::tape,fixed,by simp [p,tokenOf,t,mt],by simp [p,raw],
      prepend_spelling p tape all (by simp [Spelled,p,t])⟩
  | @gap c chunk tail ts lead m _ ih =>
    obtain ⟨tape,run,mt,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.gap,c::chunk⟩
    have words := take_drop_maximal horizontal chunk tail m
    have exec : attach662 (.gap::ts) (c::(chunk ++ tail)) = some (p::tape) := by
      simp [attach662,lead,words.1,words.2,run,p]
    exact ⟨p::tape,exec,by simp [p,tokenOf,mt],by simp [p,raw],
      prepend_spelling p tape all (by simp [p,Spelled,lead,m.1])⟩
  | @path tail ts _ ih =>
    obtain ⟨tp,run,mt,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.path,[':',':']⟩
    have fixed := fixed_attach .path (by decide) tail ts tp run
    exact ⟨p::tp,fixed,by simp [p,tokenOf,mt],by simp [p,raw],
      prepend_spelling p tp all rfl⟩
  | @arrow tail ts _ ih =>
    obtain ⟨tp,run,mt,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.arrow,['-','>']⟩
    have fixed := fixed_attach .arrow (by decide) tail ts tp run
    exact ⟨p::tp,fixed,by simp [p,tokenOf,mt],by simp [p,raw],
      prepend_spelling p tp all rfl⟩
  | @literal chunk tail ts _ _ ih =>
    obtain ⟨tp,run,mt,raw,all⟩ := ih
    let t : Token := .literal (String.ofList chunk)
    let p : SpellingPiece := ⟨t,'"' :: (chunk ++ ['"'])⟩
    have fixed := fixed_attach t (by simp [t]) tail ts tp run
    simp only [t,fixedSpelling662,String.toList_ofList,List.cons_append,List.append_assoc] at fixed
    exact ⟨p::tp,fixed,by simp [p,tokenOf,t,mt],by simp [p,raw,List.append_assoc],
      prepend_spelling p tp all (by simp [Spelled,p,t])⟩
  | @mark c tail ts _ _ _ ih =>
    obtain ⟨tp,run,mt,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.p c,[c]⟩
    have fixed := fixed_attach (.p c) (by simp) tail ts tp run
    exact ⟨p::tp,fixed,by simp [p,tokenOf,mt],by simp [p,raw],
      prepend_spelling p tp all rfl⟩

/-- Takes the genuine cut points of the terminal token shape. Includes
the exact horizontal gap separately rather than joining it to the ML
argument or the member tail. -/
def cut662 (p : Pieces) (tape : List SpellingPiece) : OwnedTape :=
  let nr := (recvCore p.recv).length
  let h := tape.take 6
  let afterHeader := tape.drop 6
  let r := afterHeader.take nr
  let afterReceiver := afterHeader.drop nr
  ⟨h,r,afterReceiver.take 2,(afterReceiver.drop 2).take 1,afterReceiver.drop 3⟩

private theorem map_split {α β : Type} (f : α → β) (xs : List α) (l r : List β)
    (eq : xs.map f = l ++ r) :
    (xs.take l.length).map f = l ∧ (xs.drop l.length).map f = r := by
  rw [List.map_take,List.map_drop,eq,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

private theorem rem_join (p : OwnedTape) : rawOf p.pieces =
    rawOf p.header ++ rawOf p.receiver ++ rawOf p.field ++ rawOf p.separator ++ rawOf p.argument := by
  simp only [OwnedTape.pieces,rawOf,List.flatMap_append,String.ofList_append]

private theorem cut_parts (p : Pieces) (tape : List SpellingPiece) :
    (cut662 p tape).pieces = tape := by
  let left := tape.drop 6
  let rest := left.drop (recvCore p.recv).length
  have middle := List.take_append_drop (recvCore p.recv).length left
  have header := List.take_append_drop 6 tape
  have tail := List.take_append_drop 2 rest
  have last := List.take_append_drop 1 (rest.drop 2)
  have final : (rest.drop 2).drop 1 = rest.drop 3 := by rw [List.drop_drop]
  change tape.take 6 ++ left.take (recvCore p.recv).length ++ rest.take 2 ++
    (rest.drop 2).take 1 ++ rest.drop 3 = tape
  rw [← final]
  simp only [List.append_assoc,last,tail]
  change tape.take 6 ++ (left.take (recvCore p.recv).length ++ left.drop (recvCore p.recv).length) = tape
  rw [middle]
  exact header

theorem cut_written (p : Pieces) (tape : List SpellingPiece) (text : String)
    (mapped : tape.map tokenOf = writtenTokens p.binding p.method p.recv p.arg)
    (raw : tape.flatMap (·.chars) = text.toList)
    (all : ∀ t ∈ tape, Spelled t) :
    OnePhysicalCall text p.binding p.method p.recv p.arg (cut662 p tape) := by
  have shape : writtenTokens p.binding p.method p.recv p.arg =
      [.word "my",.gap,.word p.binding,.gap,.p '=',.gap] ++
        (recvCore p.recv ++ (fieldCore p.method ++ ([.gap] ++ argCore p.arg))) := by
    simp [writtenTokens,bindingHead,methodHead,recvCore,fieldCore,argCore,List.append_assoc]
  rw [shape] at mapped
  have h := map_split tokenOf tape _ _ mapped
  change (tape.take 6).map tokenOf = _ ∧ (tape.drop 6).map tokenOf = _ at h
  have r := map_split tokenOf (tape.drop 6) _ _ h.2
  have f := map_split tokenOf ((tape.drop 6).drop (recvCore p.recv).length) _ _ r.2
  change ((_ : List SpellingPiece).take 2).map tokenOf = _ ∧
     ((_ : List SpellingPiece).drop 2).map tokenOf = _ at f
  have a := map_split tokenOf _ _ _ f.2
  have parts := cut_parts p tape
  have whole : text = rawOf (cut662 p tape).pieces := by
    rw [parts,rawOf,raw,String.ofList_toList]
  rw [rem_join] at whole
  refine ⟨h.1,r.1,f.1,a.1,?_,?_,whole⟩
  · have z := a.2
    rw [List.drop_drop] at z
    exact z
  · simpa only [parts] using all

/-- All expected child windows can be generated from original spelling
without consulting Rust's retained CST or accepting pasted window
coordinates. This is an expectation generator, not a new parser. -/
def owner662 (text : String) : Option (Pieces × OwnedTape) := do
  let ts ← tokenize text.toList.length text.toList
  let p ← decompose ts
  if readLine text then
    let tape ← attach662 ts text.toList
    some (p,cut662 p tape)
  else none

theorem owner662_from_written (text : String) (h : ByteLineWritten text) :
    ∃ p o, owner662 text = some (p,o) ∧
      OnePhysicalCall text p.binding p.method p.recv p.arg o := by
  have exec := (written_line_exact _).mpr h
  obtain ⟨ts,lx,n,m,r,a,tEq,_,_,nr,na⟩ := h
  obtain ⟨tp,att,mt,raw,all⟩ := attach_exact_for_lexed lx
  let p : Pieces := ⟨n,m,r,a⟩
  have pieces : decompose ts = some p := by
    rw [tEq,decompose_complete _ _ _ _ nr na]
  refine ⟨p,cut662 p tp,?_,?_⟩
  · simp [owner662,(tokenizer_exact _ _).mpr lx,pieces,exec,att]
  · exact cut_written p tp text (mt.trans tEq) raw all

#print axioms attach_exact_for_lexed
#print axioms cut_written
#print axioms owner662_from_written

end I137Terminal661
