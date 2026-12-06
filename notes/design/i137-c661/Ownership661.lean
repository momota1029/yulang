import Yulang.I137C661Source

namespace I137Terminal661

structure SpellingPiece where
  token : Token
  chars : List Char
  deriving DecidableEq, Repr

def Spelled (p : SpellingPiece) : Prop :=
  match p.token with
  | .word n => p.chars = n.toList ∧ p.chars ≠ []
  | .gap => p.chars ≠ [] ∧ p.chars.all horizontal = true
  | .path => p.chars = [':',':']
  | .arrow => p.chars = ['-','>']
  | .p c => p.chars = [c]
  | .literal body => p.chars = '"' :: (body.toList ++ ['"'])

private theorem spelling_cons (p : SpellingPiece) (ps : List SpellingPiece)
    (all : ∀ u ∈ ps, Spelled u) (own : Spelled p) :
    ∀ u ∈ p::ps, Spelled u := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact own
  · exact all _ ht

/-- Raw characters, including exact widths of all gaps, are partitioned
rather than reconstructed by printing a normalized token stream. -/
theorem spelling_tape {xs : List Char} {ts : List Token} (h : Lexed xs ts) :
    ∃ tape : List SpellingPiece, tape.map (·.token) = ts ∧
      (tape.flatMap (·.chars)) = xs ∧ ∀ p ∈ tape, Spelled p := by
  induction h with
  | empty => exact ⟨[],rfl,rfl,by simp⟩
  | @word c chunk rest ts _ _ _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.word (String.ofList (c::chunk)),c::chunk⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],spelling_cons _ _ all (by simp [Spelled,p])⟩
  | @gap c chunk rest ts first h _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.gap,c::chunk⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],
      spelling_cons _ _ all (by simp [Spelled,p,first,h.1])⟩
  | @path rest ts _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.path,[':',':']⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],spelling_cons _ _ all rfl⟩
  | @arrow rest ts _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.arrow,['-','>']⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],spelling_cons _ _ all rfl⟩
  | @literal chunk rest ts h _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.literal (String.ofList chunk),'"' :: (chunk ++ ['"'])⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],spelling_cons _ _ all (by simp [Spelled,p])⟩
  | @mark c rest ts _ _ _ ih =>
    obtain ⟨t,ht,raw,all⟩ := ih
    let p : SpellingPiece := ⟨.p c,[c]⟩
    exact ⟨p::t,by simp [p,ht],by simp [p,raw],spelling_cons _ _ all rfl⟩

private theorem split_tape {α β : Type} (f : α → β) (tape : List α) (ls rs : List β)
    (h : tape.map f = ls ++ rs) :
    ∃ pre post, tape = pre ++ post ∧ pre.map f = ls ∧ post.map f = rs := by
  refine ⟨tape.take ls.length,tape.drop ls.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  · rw [List.map_drop,h,List.drop_left]

private theorem raw_append (a b : List SpellingPiece) :
    String.ofList ((a ++ b).flatMap (·.chars)) =
      String.ofList (a.flatMap (·.chars)) ++ String.ofList (b.flatMap (·.chars)) := by
  rw [List.flatMap_append,String.ofList_append]

def tokenOf (p : SpellingPiece) : Token := p.token
def rawOf (ps : List SpellingPiece) : String := String.ofList (ps.flatMap (·.chars))

def recvCore (r : List Token) : List Token := .p '(' :: (r ++ [.p ')'])
def fieldCore (m : String) : List Token := [.p '.',.word m]
def argCore (a : List Token) : List Token := .p '(' :: (a ++ [.p ')'])

structure OwnedTape where
  header : List SpellingPiece
  receiver : List SpellingPiece
  field : List SpellingPiece
  separator : List SpellingPiece
  argument : List SpellingPiece

def OwnedTape.pieces (p : OwnedTape) : List SpellingPiece :=
  p.header ++ p.receiver ++ p.field ++ p.separator ++ p.argument

/-- The split is at the actual spelling of the receiver's and argument's
parentheses, never at a similarly named node elsewhere in the source. -/
def OnePhysicalCall (text : String) (n m : String) (r a : List Token) (p : OwnedTape) : Prop :=
  p.header.map tokenOf = [.word "my",.gap,.word n,.gap,.p '=',.gap] ∧
  p.receiver.map tokenOf = recvCore r ∧
  p.field.map tokenOf = fieldCore m ∧
  p.separator.map tokenOf = [.gap] ∧
  p.argument.map tokenOf = argCore a ∧
  (∀ t ∈ p.pieces, Spelled t) ∧
  text = rawOf p.header ++ rawOf p.receiver ++ rawOf p.field ++ rawOf p.separator ++ rawOf p.argument

theorem physical_owner_witness (text : String) (h : ByteLineWritten text) :
    ∃ n m r a p,
      plainName n = true ∧ plainName m = true ∧ Receiver r ∧ Ordinary a ∧
      OnePhysicalCall text n m r a p := by
  obtain ⟨tokens,lex,n,m,r,a,eq,nm,mm,rr,aa⟩ := h
  obtain ⟨tape,mapped,raw,all⟩ := spelling_tape lex
  change tape.map tokenOf = tokens at mapped
  have shape : writtenTokens n m r a =
      [.word "my",.gap,.word n,.gap,.p '=',.gap] ++
        recvCore r ++ fieldCore m ++ [.gap] ++ argCore a := by
    simp [writtenTokens, bindingHead, methodHead, recvCore, fieldCore, argCore,List.append_assoc]
  rw [eq,shape] at mapped
  simp only [List.append_assoc] at mapped
  obtain ⟨head,rest,st,heads,rem⟩ := split_tape tokenOf tape
      [.word "my",.gap,.word n,.gap,.p '=',.gap] _ mapped
  obtain ⟨receiver,rest2,st2,recs,rem2⟩ := split_tape tokenOf rest (recvCore r) _ rem
  obtain ⟨field,rest3,st3,fields,rem3⟩ := split_tape tokenOf rest2 (fieldCore m) _ rem2
  have rem4 : rest3.map tokenOf = [.gap] ++ argCore a := rem3
  obtain ⟨gap,arg,st4,gaps,args⟩ := split_tape tokenOf rest3 [.gap] (argCore a) rem4
  let p : OwnedTape := ⟨head,receiver,field,gap,arg⟩
  have cut : tape = p.pieces := by
    simp only [OwnedTape.pieces,p]
    rw [st,st2,st3,st4]
    simp only [List.append_assoc]
  rw [cut] at raw all
  refine ⟨n,m,r,a,p,nm,mm,rr,aa,heads,recs,fields,gaps,args,all,?_⟩
  have same : text = rawOf p.pieces := by
    unfold rawOf
    rw [raw,String.ofList_toList]
  rw [same]
  simp only [OwnedTape.pieces,rawOf,raw_append]

/-- Both bindings in this uniqueness statement are witnessed in the same
physical input tokens, so witnesses from another chain cannot be mixed. -/
theorem terminal_owner_unique {ts n m r a n' m' r' a'}
    (h : ts = writtenTokens n m r a) (k : ts = writtenTokens n' m' r' a')
    (recv : Receiver r) (arg : Ordinary a) (recv' : Receiver r') (arg' : Ordinary a') :
    (Pieces.mk n m r a) = Pieces.mk n' m' r' a' := by
  have p : decompose ts = some ⟨n,m,r,a⟩ := h.symm ▸ decompose_complete n m r a recv arg
  have q : decompose ts = some ⟨n',m',r',a'⟩ := k.symm ▸ decompose_complete n' m' r' a' recv' arg'
  exact Option.some.inj (p.symm.trans q)

#print axioms physical_owner_witness
#print axioms terminal_owner_unique

end I137Terminal661
