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
