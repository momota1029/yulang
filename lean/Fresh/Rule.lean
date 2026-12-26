import Std

/-! §9. Sequence, first successful prefix and whole-input checks.
    A primitive consumes one prefix or rejects it. Captures here
    contain the consumed strings, in sequence order. -/
namespace Fresh.Rule
abbrev Text := List Char
abbrev Captures := List (Nat × Text)
abbrev Result := Text × Captures

structure Item where
  take : Text → Option (Text × Text)
  name : Option Nat

def Item.valid (op : Item) :=
  ∀ input word rest, op.take input = some (word,rest) → word ++ rest = input

/-- A literal token may succeed only between boundaries of the original
input. The boundary predicate is supplied by the text layer; this model
does not compute Unicode segmentation or choose the index encoding. -/
def Item.tokenAt (source token : Text) (boundary : Nat → Bool) (name : Option Nat) : Item where
  name
  take input :=
    let offset := source.length - input.length
    if source.drop offset = input ∧ boundary offset = true ∧
        boundary (offset + token.length) = true ∧ input.take token.length = token then
      some (token, input.drop token.length)
    else none

theorem Item.tokenAt_exact (source token input word rest : Text) (boundary : Nat → Bool)
    (name : Option Nat) :
    (Item.tokenAt source token boundary name).take input = some (word, rest) ↔
      let offset := source.length - input.length
      source.drop offset = input ∧ boundary offset = true ∧
        boundary (offset + token.length) = true ∧ input.take token.length = token ∧
        word = token ∧ rest = input.drop token.length := by
  simp only [tokenAt]
  split
  · rename_i ok
    obtain ⟨hsource, hstart, hend, hprefix⟩ := ok
    simp [hsource, hstart, hend, hprefix, eq_comm]
  · rename_i rejected
    exact ⟨by simp, fun h => False.elim (rejected ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩

theorem Item.tokenAt_valid (source token : Text) (boundary : Nat → Bool) (name : Option Nat) :
    Item.valid (Item.tokenAt source token boundary name) := by
  intro input word rest h
  obtain ⟨_, _, _, matched, hw, hr⟩ := (Item.tokenAt_exact _ _ _ _ _ _ _).mp h
  rw [hw, hr]
  exact (congrArg (· ++ input.drop token.length) matched.symm).trans (List.take_append_drop _ _)

/-- A sufficient local test may skip an index lookup. Both cuts of a
token still refer to the original input, including after backtracking. -/
theorem Item.tokenAt_fast (source token : Text) (boundary fast : Nat → Bool)
    (safe : ∀ i, fast i → boundary i) (name : Option Nat) :
    Item.tokenAt source token (fun i => fast i || boundary i) name =
      Item.tokenAt source token boundary name := by
  have same : (fun i => fast i || boundary i) = boundary := by
    funext i
    cases h : fast i with
    | false => rfl
    | true => simp [safe i h]
  rw [same]

def Item.save (op : Item) (w : Text) : Captures :=
  match op.name with
  | some k => [(k,w)]
  | none => []

/-- Consume a fast prefix until the local test cannot classify a character.
At that point the reference predicate sees the *entire* remaining suffix. -/
def wordFast (localTest : Char → Option Bool) (accept : Char → Bool) : Text → Text
  | [] => []
  | c :: cs =>
    match localTest c with
    | some true => c :: wordFast localTest accept cs
    | some false => []
    | none => (c :: cs).takeWhile accept

theorem wordFast_exact (localTest : Char → Option Bool) (accept : Char → Bool)
    (agree : ∀ c b, localTest c = some b → accept c = b) (s : Text) :
    wordFast localTest accept s = s.takeWhile accept := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    cases h : localTest c with
    | none => simp [wordFast, h]
    | some b =>
      have ok := agree c b h
      cases b <;> simp [wordFast, h, ok, ih]

/-- A successful whole match stores each string independently. If the
small representation cannot hold it, preserve the complete original. -/
def storeCapture {Small : Type} (pack : Text → Option Small) (s : Text) : Small ⊕ Text :=
  match pack s with
  | some v => .inl v
  | none => .inr s

theorem captures_exact {Small : Type} (pack : Text → Option Small) (read : Small → Text)
    (ok : ∀ s v, pack s = some v → read v = s) (cs : Captures) :
    (cs.map (Prod.map id (storeCapture pack))).map (Prod.map id (Sum.elim read id)) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨name, text⟩ := c
    rw [List.map_cons, List.map_cons, ih]
    cases h : pack text with
    | none => simp [Prod.map, storeCapture, h]
    | some v => simp [Prod.map, storeCapture, h, ok text v h]

inductive Parses : List Item → Text → Text → Captures → Prop
  | nil (s) : Parses [] s s []
  | cons (op ops s w t u cs) (ok : Item.take op s = some (w,t))
      (tail : Parses ops t u cs) : Parses (op::ops) s u (op.save w ++ cs)

theorem suffix {ops s t cs} (h : Parses ops s t cs) (valid : ∀ i ∈ ops, Item.valid i) :
    ∃ pre, pre ++ t = s := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons op ops s w t u cs ok tail ih =>
    obtain ⟨pre,hp⟩ := ih (fun i m => valid i (by simp [m]))
    exact ⟨w ++ pre,by rw [List.append_assoc,hp, valid op (by simp) _ _ _ ok]⟩

def seq : List Item → Text → Option Result
  | [],s => some (s,[])
  | op::ops,s => do
    let (w,t) ← op.take s
    let (u,cs) ← seq ops t
    return (u,op.save w ++ cs)

theorem seq_exact (ops s t cs) : seq ops s = some (t,cs) ↔ Parses ops s t cs := by
  constructor
  · induction ops generalizing s cs with
    | nil => intro h; simp [seq] at h; obtain ⟨rfl,rfl⟩ := h; exact .nil _
    | cons op ops ih =>
      intro h
      cases a : op.take s with
      | none => simp [seq,a] at h
      | some wt =>
        obtain ⟨w,u⟩ := wt
        cases b : seq ops u with
        | none => simp [seq,a,b] at h
        | some tc =>
          obtain ⟨v,tail⟩ := tc
          simp [seq,a,b] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .cons _ _ _ _ _ _ _ a (ih _ _ b)
  · intro h
    induction h with
    | nil => rfl
    | cons _ _ _ _ _ _ _ ok _ ih => simp [seq,ok,ih]

/-- No residual input or partial capture escapes a failed alternative. -/
def first (s : Text) : List (List Item) → Option Result
  | [] => none
  | p::ps => match seq p s with
    | none => first s ps
    | some r => some r

/-- A nested recognizer needs the suffix but never exposes its own
capture slots. In particular it must still commit to a *prefix*. -/
def seqRest : List Item → Text → Option Text
  | [], s => some s
  | op :: ops, s => (op.take s).bind fun (_, t) => seqRest ops t

def firstRest (s : Text) : List (List Item) → Option Text
  | [] => none
  | p :: ps => match seqRest p s with
    | none => firstRest s ps
    | some t => some t

theorem seqRest_eq (ops : List Item) (s : Text) :
    seqRest ops s = (seq ops s).map Prod.fst := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases h : op.take s with
    | none => simp [seqRest, seq, h]
    | some wt =>
      obtain ⟨w,t⟩ := wt
      cases hs : seq ops t <;> simp [seqRest, seq, h, ih, hs]

theorem firstRest_eq (ps : List (List Item)) (s : Text) :
    firstRest s ps = (first s ps).map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : seq p s <;> simp [firstRest, seqRest_eq, first, h, ih]

def whole (s : Text) (ps : List (List Item)) : Option Captures :=
  match first s ps with
  | some ([],cs) => some cs
  | _ => none

theorem committed (s ps p cs c rest) (h : Parses p s (c::rest) cs) :
    whole s (p::ps) = none := by
  simp [whole,first,(seq_exact _ _ _ _).mpr h]

theorem exact (s ps cs) : whole s ps = some cs ↔
    ∃ before p after, ps = before ++ p::after ∧
      (∀ q ∈ before, seq q s = none) ∧ Parses p s [] cs := by
  constructor
  · induction ps with
    | nil => simp [whole,first]
    | cons p ps ih =>
      intro h
      cases a : seq p s with
      | none =>
        obtain ⟨bs,q,tail,e,all,ok⟩ := ih (by simpa [whole,first,a] using h)
        exact ⟨p::bs,q,tail,by simp [e],by simp [a]; exact all,ok⟩
      | some r =>
        obtain ⟨t,found⟩ := r
        cases t with
        | cons => simp [whole,first,a] at h
        | nil =>
          simp [whole,first,a] at h
          exact ⟨[],p,ps,rfl,by simp,(seq_exact _ _ _ _).mp (h ▸ a)⟩
  · rintro ⟨bs,p,tail,rfl,all,ok⟩
    induction bs with
    | nil => simp [whole,first,(seq_exact _ _ _ _).mpr ok]
    | cons q qs ih =>
      have h := all q (by simp)
      simpa [whole,first,h] using ih (fun x m => all x (by simp [m]))

/-- A matching constructor alone does not bind a parser pattern.
An unselected payload, a failed rule and an unconsumed suffix all miss. -/
def payload (tag expected : Nat) (s : Text) (ps : List (List Item)) :=
  if tag = expected then whole s ps else none

theorem payload_match (tag expected : Nat) (s ps cs) :
    payload tag expected s ps = some cs ↔
      tag = expected ∧ ∃ before p after, ps = before ++ p::after ∧
        (∀ q ∈ before, seq q s = none) ∧ Parses p s [] cs := by
  by_cases h : tag = expected <;> simp [payload, h, Fresh.Rule.exact]

/-- A checked rule used as a parser returns its captures and the
unconsumed suffix of the same match. No second run is required. -/
def readPrefix (s : Text) (ps : List (List Item)) := first s ps

theorem prefix_whole (s ps cs) :
    whole s ps = some cs ↔ readPrefix s ps = some ([], cs) := by
  unfold whole readPrefix
  cases first s ps with
  | none => simp
  | some r =>
    obtain ⟨rest, got⟩ := r
    cases rest <;> simp

/-- Accepted positions for the tail of a lazy repetition, starting
with the current position. A step is allowed to consume at most the
remaining input. A zero length match does not open a second attempt. -/
def positions (op : Item) : Nat → Text → List Text
  | 0, s => [s]
  | n+1, s =>
    s :: match op.take s with
      | some (_, t) => if t.length < s.length then positions op n t else []
      | none => []

theorem positions_stall (op : Item) (s w : Text) (h : op.take s = some (w, s)) (n) :
    positions op n s = [s] := by
  cases n <;> simp [positions, h]

/-- A nested string handler starts with the caller's suffix, line
and column. On failure its *cursor* is discarded; the external trace
of the call is retained independently of that decision. -/
structure Cursor where
  rest : Text
  line : Nat
  column : Nat

def trial {E A : Type} (start : Cursor)
    (parser : Cursor → List E × Option (A × Cursor)) : List E × Option A × Cursor :=
  let (log, found) := parser start
  match found with
  | none => (log, none, start)
  | some (value, after) => (log, some value, after)

theorem trial_failure {E A : Type} (start : Cursor)
    (parser : Cursor → List E × Option (A × Cursor)) (log : List E)
    (failed : parser start = (log, none)) :
    trial start parser = (log, none, start) := by simp [trial, failed]

theorem trial_success {E A : Type} (start after : Cursor)
    (parser : Cursor → List E × Option (A × Cursor)) (log : List E) (value : A)
    (found : parser start = (log, some (value, after))) :
    trial start parser = (log, some value, after) := by simp [trial, found]

/-- Each attempt runs the suffix at a saved input. The trace is
observable even on failure. A successful attempt commits its result. -/
def attempts {E A : Type} (suffix : Text → List E × Option A) :
    List Text → List E × Option A
  | [] => ([], none)
  | t :: ts =>
    let (log, out) := suffix t
    match out with
    | some a => (log, some a)
    | none =>
      let (more, next) := attempts suffix ts
      (log ++ more, next)

/-- A required delimiter can rule out cuts before trying the rest.
Failures that report a position or emit any event are not silent. -/
theorem skip_silent_misses {E A : Type} (suffix : Text → List E × Option A)
    (possible : Text → Bool) (silent : ∀ p, possible p = false → suffix p = ([], none))
    (cuts : List Text) :
    attempts suffix (cuts.filter possible) = attempts suffix cuts := by
  induction cuts with
  | nil => rfl
  | cons p ps ih =>
    cases h : possible p with
    | false => simp [h, attempts, silent p h, ih]
    | true => simp [h, attempts, ih]

theorem first_success {E A : Type} (suffix : Text → List E × Option A)
    (prior : List Text) (t : Text) (later : List Text) (log : List E) (out : A)
    (miss : ∀ p ∈ prior, (suffix p).2 = none)
    (hit : suffix t = (log, some out)) :
    attempts suffix (prior ++ t :: later) =
      (prior.flatMap (fun p => (suffix p).1) ++ log, some out) := by
  induction prior with
  | nil => simp [attempts, hit]
  | cons p ps ih =>
    have hm := miss p (by simp)
    have step := ih (fun q hq => miss q (by simp [hq]))
    simp [attempts, hm, step]

/-- For an interior `..`, candidates are suffixes at successive text
boundaries. The captured prefix is the part before the *attempt*,
not the part before the final cursor of the successful suffix. -/
def spanTry {E A : Type} (source : Text) (suffix : Text → List E × Option A)
    (rest : Text) : List E × Option (Text × A) :=
  let (effects, result) := suffix rest
  (effects, result.map (fun a => (source.take (source.length - rest.length), a)))

theorem first_span {E A : Type} (suffix : Text → List E × Option A)
    (prior later : List Text) (word rest : Text) (log : List E) (out : A)
    (miss : ∀ p ∈ prior, (suffix p).2 = none)
    (hit : suffix rest = (log, some out)) :
    attempts (spanTry (word ++ rest) suffix) (prior ++ rest :: later) =
      (prior.flatMap (fun p => (suffix p).1) ++ log, some (word, out)) := by
  apply first_success
  · intro p hp
    simp [spanTry, miss p hp]
  · simp [spanTry, hit]

/-- A previous split exhausted the final segment of the same ordered
cuts. Only a success reads the captured prefix, so a different starting
position may discard this whole segment when its failure was silent. -/
theorem skip_exhausted_span {E A : Type} (suffix : Text → List E × Option A)
    (old current : Text) (fresh exhausted : List Text)
    (failed : attempts (spanTry old suffix) exhausted = ([], none)) :
    attempts (spanTry current suffix) (fresh ++ exhausted) =
      attempts (spanTry current suffix) fresh := by
  have silent : attempts (spanTry current suffix) exhausted = ([], none) := by
    clear fresh
    induction exhausted with
    | nil => rfl
    | cons p ps ih =>
      cases h : (suffix p).2 with
      | some a => simp [attempts, spanTry, h] at failed
      | none =>
        have split : (suffix p).1 = [] ∧ attempts (spanTry old suffix) ps = ([], none) := by
          simpa [attempts, spanTry, h, and_assoc, Prod.ext_iff] using failed
        simp [attempts, spanTry, h, split.1, ih split.2]
  induction fresh with
  | nil => exact silent
  | cons p ps ih => simp [attempts, ih]

/-- Selection of unlabelled slots is independent of the values in
them. The inference and execution interpretations use the same order. -/
inductive Output (A : Type) where
  | unit
  | single (a : A)
  | tuple (values : List A)
  | record (fields : List (String × A))

def collect {A : Type} (short : Bool) (fields : List (String × A)) (values : List A) : Output A :=
  match fields, short, values with
  | [], false, [a] => .single a
  | [], false, a :: b :: tail => .tuple (a :: b :: tail)
  | [], _, _ => .unit
  | _, _, _ => .record fields

def Output.map {A B : Type} (f : A → B) : Output A → Output B
  | .unit => .unit
  | .single a => .single (f a)
  | .tuple xs => .tuple (xs.map f)
  | .record xs => .record (xs.map (fun x => (x.1, f x.2)))

theorem collect_map {A B : Type} (f : A → B) (short : Bool)
    (fields : List (String × A)) (values : List A) :
    (collect short fields values).map f =
      collect short (fields.map (fun x => (x.1, f x.2))) (values.map f) := by
  cases fields with
  | cons => simp [collect, Output.map]
  | nil =>
    cases values with
    | nil => cases short <;> rfl
    | cons _ xs => cases xs <;> cases short <;> rfl

def checks : List Item → Text → Nat
  | [],_ => 0
  | op::ops,s => match op.take s with
    | none => 1
    | some (_,t) => checks ops t + 1

def work (s : Text) : List (List Item) → Nat
  | [] => 0
  | p::ps => checks p s + if (seq p s).isSome then 0 else work s ps

/-- Counts primitive calls. Reading and matching a string is not unit cost. -/
theorem cost (s ps) : work s ps ≤ (ps.map List.length).sum := by
  have row (p : List Item) (t) : checks p t ≤ p.length := by
    induction p generalizing t with
    | nil => exact Nat.le_refl _
    | cons op ops ih => cases h : op.take t <;> simp [checks,h,ih]
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [work,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (row _ _) (by split; exact Nat.zero_le _; exact ih)
end Fresh.Rule
