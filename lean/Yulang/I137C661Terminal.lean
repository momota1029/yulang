import Lean

namespace I137Terminal661

inductive Token where
  | word (name : String)
  | p (spelling : Char)
  | gap
  | path
  | arrow
  | literal (payload : String)
  deriving DecidableEq, Repr

def nameHead (c : Char) : Bool := c.toNat < 128 && c.isAlpha
def nameTail (c : Char) : Bool := c.toNat < 128 && (c.isAlphanum || c == '_')
def horizontal (c : Char) : Bool := c == ' ' || c == '\t'
def simpleLiteralChar (c : Char) : Bool :=
  c != '"' && c != '\\' && c != '%' && c != '\r' && c != '\n'

/-- Maximal words and horizontal runs; a terminal name is in the ASCII
subset of C651, not a new identifier rule for the language. -/
def tokenize : Nat → List Char → Option (List Token)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, c::cs =>
    if nameHead c then
      let name := String.ofList (c :: cs.takeWhile nameTail)
      (tokenize fuel (cs.dropWhile nameTail)).map (.word name :: ·)
    else if horizontal c then
      (tokenize fuel (cs.dropWhile horizontal)).map (.gap :: ·)
    else if c = ':' ∧ cs.head? = some ':' then
      (tokenize fuel (cs.drop 1)).map (.path :: ·)
    else if c = '-' ∧ cs.head? = some '>' then
      (tokenize fuel (cs.drop 1)).map (.arrow :: ·)
    else if c = '"' then
      let payload := cs.takeWhile simpleLiteralChar
      match cs.dropWhile simpleLiteralChar with
      | '"'::tail => (tokenize fuel tail).map (.literal (String.ofList payload) :: ·)
      | _ => none
    else if c ∈ ['=', '(', ')', '.', '[', ']', '{', '}', ':', '\\'] then
      (tokenize fuel cs).map (.p c :: ·)
    else none

/-- A conservative set of contextual/control words outside the pilot's
plain-expression names. This is not a global list of reserved spellings. -/
def plainName (s : String) : Bool :=
  !["if","elsif","else","case","catch","for","while","with","as","do",
     "return","first","last","my","our","pub","mod","use","role","impl",
     "act","type","struct","enum","rule","true","false"].contains s

inductive Ordinary : List Token → Prop
  | selected {n t} : plainName n = true → plainName t = true →
      Ordinary [.word n,.path,.word t]
  | application {f x} : plainName f = true → plainName x = true →
      Ordinary [.word f,.gap,.word x]
  | listApplication {f x} : plainName f = true → plainName x = true →
      Ordinary [.p '[',.word f,.gap,.word x,.p ']']
  | recordApplication {l f x} : plainName l = true → plainName f = true → plainName x = true →
      Ordinary [.p '{',.word l,.p ':',.gap,.word f,.gap,.word x,.p '}']

inductive Receiver : List Token → Prop
  | ordinary {xs} : Ordinary xs → Receiver xs
  | literalField {l x s} : plainName l = true → plainName x = true →
      Receiver [.p '{',.word l,.p ':',.gap,.p '\\',.word x,.gap,.arrow,.gap,.literal s,.p '}']
  | nominalField {owner l e tag} :
      plainName owner = true → plainName l = true → plainName e = true → plainName tag = true →
      Receiver [.word owner,.gap,.p '{',.gap,.word l,.p ':',.gap,.word e,.path,.word tag,.gap,.p '}']

def readsOrdinary : List Token → Bool
  | [.word n,.path,.word t] => plainName n && plainName t
  | [.word f,.gap,.word x] => plainName f && plainName x
  | [.p '[',.word f,.gap,.word x,.p ']'] => plainName f && plainName x
  | [.p '{',.word l,.p ':',.gap,.word f,.gap,.word x,.p '}'] =>
    plainName l && plainName f && plainName x
  | _ => false

def readsReceiver : List Token → Bool
  | [.p '{',.word l,.p ':',.gap,.p '\\',.word x,.gap,.arrow,.gap,.literal _,.p '}'] =>
    plainName l && plainName x
  | [.word owner,.gap,.p '{',.gap,.word l,.p ':',.gap,.word e,.path,.word tag,.gap,.p '}'] =>
    plainName owner && plainName l && plainName e && plainName tag
  | other => readsOrdinary other

theorem ordinary_exact (xs : List Token) : readsOrdinary xs = true ↔ Ordinary xs := by
  constructor
  · intro h
    unfold readsOrdinary at h
    split at h
    all_goals try simp only [Bool.and_eq_true] at h
    · rcases h with ⟨a,b⟩
      exact .selected a b
    · rcases h with ⟨a,b⟩
      exact .application a b
    · rcases h with ⟨a,b⟩
      exact .listApplication a b
    · rcases h with ⟨⟨a,b⟩,c⟩
      exact .recordApplication a b c
    · contradiction
  · intro h
    cases h <;> simp [readsOrdinary, *]

theorem receiver_exact (xs : List Token) : readsReceiver xs = true ↔ Receiver xs := by
  constructor
  · intro h
    unfold readsReceiver at h
    split at h
    all_goals try simp only [Bool.and_eq_true] at h
    · rcases h with ⟨a,b⟩
      exact .literalField a b
    · rcases h with ⟨abc,d⟩
      rcases abc with ⟨⟨a,b⟩,c⟩
      exact .nominalField a b c d
    · exact .ordinary ((ordinary_exact _).mp h)
  · intro h
    cases h with
    | ordinary h => cases h <;> simp [readsReceiver, readsOrdinary, *]
    | literalField h j => simp [readsReceiver,h,j]
    | nominalField h j k l => simp [readsReceiver,h,j,k,l]

theorem ordinary_no_close {xs} (h : Ordinary xs) : Token.p ')' ∉ xs := by
  cases h <;> simp
theorem receiver_no_close {xs} (h : Receiver xs) : Token.p ')' ∉ xs := by
  cases h with
  | ordinary h => exact ordinary_no_close h
  | literalField => simp
  | nominalField => simp

def firstClose : List Token → Option (List Token × List Token)
  | [] => none
  | t::rest => if t = .p ')' then some ([],rest)
      else (firstClose rest).map (fun (a,b) => (t::a,b))

theorem split_sound {xs a b} (h : firstClose xs = some (a,b)) :
    xs = a ++ [.p ')'] ++ b ∧ Token.p ')' ∉ a := by
  induction xs generalizing a b with
  | nil => contradiction
  | cons t ts ih =>
    simp only [firstClose] at h
    split at h
    · rename_i ht
      cases h
      simp [ht]
    · rename_i ht
      cases er : firstClose ts with
      | none => simp [er] at h
      | some p =>
        rcases p with ⟨l,r⟩
        rw [er] at h
        have ⟨eq,absent⟩ := ih er
        cases h
        exact ⟨congrArg (t :: ·) eq, by simp [Ne.symm ht,absent]⟩

theorem split_complete (a b : List Token) (h : Token.p ')' ∉ a) :
    firstClose (a ++ [.p ')'] ++ b) = some (a,b) := by
  induction a with
  | nil => simp [firstClose]
  | cons t ts ih =>
    have hd : t ≠ .p ')' := fun eq => h (by simp [eq])
    have tl : Token.p ')' ∉ ts := fun p => h (List.mem_cons_of_mem _ p)
    change firstClose (t :: (ts ++ [.p ')'] ++ b)) = some (t :: ts,b)
    simp only [firstClose, ite_eq_right hd, ih tl, Option.map_some]

def bindingHead (n : String) : List Token :=
  [.word "my",.gap,.word n,.gap,.p '=',.gap,.p '(']
def methodHead (m : String) : List Token := [.p '.',.word m,.gap,.p '(']

def writtenTokens (n m : String) (recv arg : List Token) : List Token :=
  bindingHead n ++ recv ++ [.p ')'] ++ methodHead m ++ arg ++ [.p ')']

/-- Explicit source judgment for the bounded terminal shape. It mentions
neither a method winner, type information, nor the packet checker. -/
def TerminalWritten (xs : List Token) : Prop :=
  ∃ n m recv arg, xs = writtenTokens n m recv arg ∧
    plainName n = true ∧ plainName m = true ∧ Receiver recv ∧ Ordinary arg

def bindingFrame : List Token → Option (String × List Token)
  | .word "my" :: .gap :: .word n :: .gap :: .p '=' :: .gap :: .p '(' :: rest => some (n,rest)
  | _ => none

def methodFrame : List Token → Option (String × List Token)
  | .p '.' :: .word m :: .gap :: .p '(' :: rest => some (m,rest)
  | _ => none

theorem binding_sound {xs n rest} (h : bindingFrame xs = some (n,rest)) :
    xs = bindingHead n ++ rest := by
  unfold bindingFrame at h
  split at h
  · cases h
    rfl
  · contradiction
theorem method_sound {xs n rest} (h : methodFrame xs = some (n,rest)) :
    xs = methodHead n ++ rest := by
  unfold methodFrame at h
  split at h
  · cases h
    rfl
  · contradiction

structure Pieces where
  binding : String
  method : String
  recv : List Token
  arg : List Token
  deriving DecidableEq, Repr

def decompose (xs : List Token) : Option Pieces := do
  let (n,afterBinding) ← bindingFrame xs
  let (r,afterReceiver) ← firstClose afterBinding
  let (m,afterMethod) ← methodFrame afterReceiver
  let (a,[]) ← firstClose afterMethod | none
  return ⟨n,m,r,a⟩

theorem decompose_sound {xs p} (h : decompose xs = some p) :
    xs = writtenTokens p.binding p.method p.recv p.arg := by
  unfold decompose at h
  obtain ⟨⟨n,xb⟩,eb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r,xr⟩,er,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m,xm⟩,em,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,tail⟩,ea,h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons x rest => contradiction
  | nil =>
    cases h
    rw [binding_sound eb,(split_sound er).1,method_sound em,(split_sound ea).1]
    simp [writtenTokens,List.append_assoc]

theorem decompose_complete (n m : String) (r a : List Token)
    (hr : Receiver r) (ha : Ordinary a) :
    decompose (writtenTokens n m r a) = some ⟨n,m,r,a⟩ := by
  have frameB (tail) : bindingFrame (bindingHead n ++ tail) = some (n,tail) := rfl
  have frameM (tail) : methodFrame (methodHead m ++ tail) = some (m,tail) := rfl
  have splitR (tail : List Token) : firstClose (r ++ (.p ')' :: tail)) =
      some (r,tail) := by
    simpa using split_complete r tail (receiver_no_close hr)
  have splitA : firstClose (a ++ [.p ')']) = some (a,[]) := by
    simpa using split_complete a [] (ordinary_no_close ha)
  simp [decompose,writtenTokens,List.append_assoc, frameB, frameM, splitR, splitA,Option.bind]

def readsTokens (xs : List Token) : Bool :=
  (decompose xs).any (fun p =>
    plainName p.binding && plainName p.method && readsReceiver p.recv && readsOrdinary p.arg)

theorem terminal_exact (xs : List Token) : readsTokens xs = true ↔ TerminalWritten xs := by
  constructor
  · intro h
    cases e : decompose xs with
    | none => simp [readsTokens,e] at h
    | some p =>
      have hs := decompose_sound e
      obtain ⟨⟨⟨hn,hm⟩,hr⟩,ha⟩ : ((plainName p.binding = true ∧ plainName p.method = true)
          ∧ readsReceiver p.recv = true) ∧ readsOrdinary p.arg = true := by
        simpa only [readsTokens,e,Option.any_some,Bool.and_eq_true] using h
      exact ⟨p.binding,p.method,p.recv,p.arg,hs,hn,hm,
        (receiver_exact _).mp hr,(ordinary_exact _).mp ha⟩
  · rintro ⟨n,m,r,a,rfl,hn,hm,hr,ha⟩
    simp [readsTokens,decompose_complete n m r a hr ha,hn,hm,
      (receiver_exact _).mpr hr,(ordinary_exact _).mpr ha]

def readLine (s : String) : Bool := (tokenize s.length s.toList).any readsTokens

def LineWritten (s : String) : Prop :=
  ∃ tokens, tokenize s.length s.toList = some tokens ∧ TerminalWritten tokens

theorem line_exact (s : String) : readLine s = true ↔ LineWritten s := by
  cases e : tokenize s.length s.toList <;> simp [readLine,LineWritten,e,terminal_exact]

#print axioms ordinary_exact
#print axioms receiver_exact
#print axioms terminal_exact
#print axioms line_exact

end I137Terminal661
