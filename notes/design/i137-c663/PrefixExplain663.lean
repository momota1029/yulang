import Yulang.I137C663Prefix

namespace PrefixExplain663

open I137Prefix661 I137Prefix663

inductive Reason where
  | docContext | missingEscapeTarget | unicodeEscapeScope
  | inheritedLexicalEnvelope | fuelLimit
  deriving DecidableEq, Repr

def explicit (m : Region) (c : Char) (tail : List Char) : Option Reason :=
  match m with
  | .code => if c == '-' && tail.head? == some '-' then some .docContext else none
  | .escaped =>
    if c == '"' && tail.head? != some '"' then some .missingEscapeTarget
    else if c == 'u' && tail.head? == some '{' then some .unicodeEscapeScope
    else none
  | _ => none

theorem explicit_none_exact (m : Region) (c : Char) (tail : List Char) :
    explicit m c tail = none ↔ admitted m c tail = true := by
  cases m with
  | code =>
    cases h : (c == '-' && tail.head? == some '-') <;> simp [explicit,admitted,h]
  | escaped =>
    cases h : (c == '"' && tail.head? != some '"') <;>
      cases k : (c == 'u' && tail.head? == some '{') <;> simp [explicit,admitted,h,k]
  | line | block _ | quoted => simp [explicit,admitted]

structure Block where
  left : List Char
  first : Char
  rest : List Char
  reason : Reason
  deriving DecidableEq, Repr

/-- Keep the original characters before the first blocked step. This
allows UTF-8 positioning without coercing a Unicode scalar into one
byte. Scanner fuel is still only a character traversal bound. -/
private def putBack (before : List Char) (e : Except Block State) : Except Block State :=
  match e with
  | .ok s => .ok s
  | .error b => .error {b with left := before ++ b.left}

private def consumed (xs ys : List Char) : List Char :=
  xs.take (xs.length - ys.length)

private theorem rest_has_dropped (m : Region) (c : Char) (cs : List Char) :
    (readEvent m c cs).2 = cs ∨ (readEvent m c cs).2 = cs.drop 1 := by
  cases m <;> simp only [readEvent]
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · split
            · exact Or.inl rfl
            · split <;> exact Or.inl rfl
  · exact Or.inl True.intro
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
  · exact Or.inl True.intro
  · exact Or.inl True.intro

private theorem event_split (s : State) (c : Char) (cs ys : List Char) (event : Event)
    (e : readEvent s.mode c cs = (event,ys)) :
    consumed (c::cs) ys ++ ys = c::cs := by
  have drop := rest_has_dropped s.mode c cs
  rw [e] at drop
  rcases drop with eq | eq
  · change ys = cs at eq
    subst ys
    unfold consumed
    simp
  · change ys = cs.drop 1 at eq
    subst ys
    cases cs with
    | nil => rfl
    | cons d ds =>
      have sub : ds.length + 1 + 1 - ds.length = 2 := by omega
      simp [consumed,sub]

def explain : Nat → State → List Char → Except Block State
  | _, s, [] => .ok s
  | 0, _, c::cs => .error ⟨[],c,cs,.fuelLimit⟩
  | n+1, s, c::cs =>
    match explicit s.mode c cs with
    | some fault => .error ⟨[],c,cs,fault⟩
    | none =>
      let (e,ys) := readEvent s.mode c cs
      match update s e with
      | none => .error ⟨[],c,cs,.inheritedLexicalEnvelope⟩
      | some t => putBack (consumed (c::cs) ys) (explain n t ys)

private def erase : Except Block State → Option State
  | .ok s => some s
  | .error _ => none

theorem explanation_erase_exact (fuel : Nat) (s : State) (xs : List Char) :
    erase (explain fuel s xs) = readScoped fuel s xs := by
  induction fuel generalizing s xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      cases e : explicit s.mode c cs with
      | some code =>
        have bad : admitted s.mode c cs = false := by
          cases p : admitted s.mode c cs
          · rfl
          · have a := (explicit_none_exact _ _ _).mpr p
            rw [a] at e
            contradiction
        simp [explain,readScoped,e,bad,erase]
      | none =>
        have good := (explicit_none_exact _ _ _).mp e
        obtain ⟨tag,ys,h⟩ : ∃ tag ys, readEvent s.mode c cs = (tag,ys) := ⟨_,_,rfl⟩
        simp only [explain,readScoped,e,good,Bool.not_true,h]
        cases u : update s tag with
        | none => simp [erase]
        | some t =>
          change erase (putBack (consumed (c::cs) ys) (explain n t ys)) = readScoped n t ys
          rw [← ih t ys]
          cases ex : explain n t ys <;> rfl

theorem explanation_retains_exact_original {fuel : Nat} {s : State}
    {xs : List Char} {b : Block} (h : explain fuel s xs = .error b) :
    b.left ++ b.first :: b.rest = xs := by
  induction fuel generalizing s xs b with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons c cs => cases h; rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons c cs =>
      unfold explain at h
      split at h
      · cases h
        rfl
      · simp only at h
        obtain ⟨tag,ys,e⟩ : ∃ tag ys, readEvent s.mode c cs = (tag,ys) := ⟨_,_,rfl⟩
        simp only [e] at h
        split at h
        · cases h
          rfl
        · rename_i t updateEq
          cases exp : explain n t ys with
          | ok u => simp [putBack,exp] at h
          | error prev =>
            have eq := ih exp
            rw [exp] at h
            simp only [putBack,Except.error.injEq] at h
            subst b
            change (consumed (c::cs) ys ++ prev.left) ++ prev.first :: prev.rest = c::cs
            rw [List.append_assoc,eq]
            exact event_split s c cs ys tag e

def byteOffset (b : Block) : Nat := (String.ofList b.left).utf8ByteSize

theorem unicode_shift_evidence :
    let input :=  ("// 日\nmy spare = " ++ String.ofList ['"','\\','"','x','"','\n']).toList
    (match explain input.length initial input with
    | .ok _ => none
    | .error b => some (byteOffset b,b.left.length,b.reason)) = some (20,18,.missingEscapeTarget) := by
  decide +kernel

/-- The explanation's point corresponds to the precise original UTF-8
scalar, not to a character-number index into the byte array. -/
theorem explanation_marker_is_exact_utf8 {fuel s xs b}
    (h : explain fuel s xs = .error b) :
    (String.ofList xs).toUTF8.extract (byteOffset b)
      (byteOffset b + (String.singleton b.first).utf8ByteSize) =
        (String.singleton b.first).toUTF8 := by
  rw [← explanation_retains_exact_original h,
    show b.first :: b.rest = [b.first] ++ b.rest by rfl]
  simp only [String.ofList_append,String.toUTF8_eq_toByteArray,String.toByteArray_append]
  let a := (String.ofList b.left).toByteArray
  let t := (String.ofList [b.first]).toByteArray
  let r := (String.ofList b.rest).toByteArray
  change (a ++ (t ++ r)).extract a.size (a.size + t.size) = t
  rw [← ByteArray.append_assoc,ByteArray.extract_append]
  simp only [ByteArray.size_append,Nat.sub_self]
  rw [show a.size - (a.size + t.size) = 0 by omega,
    ByteArray.extract_same,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right rfl rfl

end PrefixExplain663

#print axioms PrefixExplain663.explicit_none_exact
#print axioms PrefixExplain663.explanation_erase_exact
#print axioms PrefixExplain663.explanation_retains_exact_original
#print axioms PrefixExplain663.unicode_shift_evidence

#print axioms PrefixExplain663.explanation_marker_is_exact_utf8
