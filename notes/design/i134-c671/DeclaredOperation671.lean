import AuthoredBody670

namespace Dots.I134.C671
open Dots.I137.C669 Dots.I137.C667.Mask Dots.I134.C670

def start : Bytes := [97,99,116,32]
def middle : Bytes := [58,10,32,32,32,32,111,117,114,32]
def finish : Bytes := [58,32,40,41,32,45,62,32,98,111,111,108,10]

def strip (leader raw : Bytes) : Option Bytes :=
  if raw.take leader.length = leader then some (raw.drop leader.length) else none

theorem strip_exact (leader raw rest : Bytes) :
    strip leader raw = some rest ↔ raw = leader ++ rest := by
  constructor
  · intro h
    unfold strip at h
    split at h
    · rename_i same
      have e := Option.some.inj h
      rw [← same,← e,List.take_append_drop]
    · contradiction
  · rintro rfl
    simp [strip]

structure PlainAct where
  family : Bytes
  operation : Bytes
  deriving DecidableEq, Repr

/-- Exactly one unconstrained zero-argument operation in a separately
nominated, whole two-line act declaration block, no broader name lookup. -/
def CanonicalAct (raw : Bytes) (out : PlainAct) : Prop :=
  raw = start ++ out.family ++ middle ++ out.operation ++ finish ∧
    OrdinaryWord out.family ∧ OrdinaryWord out.operation

def readAct (raw : Bytes) : Option PlainAct := do
  let rest ← strip start raw
  let (f,tail) ← readWord rest
  let next ← strip middle tail
  let (o,end') ← readWord next
  if end' = finish then some ⟨f,o⟩ else none

theorem canonical_ascii_words_only (w : Bytes) (h : OrdinaryWord w) :
    ∀ c ∈ w, asciiFieldByte c = true := by
  obtain ⟨a,as,rfl,hs,ht,_⟩ := h
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl|hc
  · simp only [Dots.I137.C668.identStart, decide_eq_true_eq] at hs
    simp only [asciiFieldByte, decide_eq_true_eq]
    rcases hs with left | right | under
    · exact Or.inl left
    · exact Or.inr (Or.inl right)
    · exact Or.inr (Or.inr (Or.inr under))
  · exact ht c hc

theorem reads_exact_canonical_act (raw : Bytes) (out : PlainAct) :
    readAct raw = some out ↔ CanonicalAct raw out := by
  unfold readAct
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,strip_exact]
  constructor
  · rintro ⟨rest,r,⟨f,tail⟩,rf,next,t,⟨o,end'⟩,ro,eq⟩
    by_cases ok : end' = finish
    · have same := Option.some.inj (show some (PlainAct.mk f o) = some out by simpa [ok] using eq)
      obtain ⟨e1,w1,_⟩ := (word_prefix_exact _ _ _).mp rf
      obtain ⟨e2,w2,_⟩ := (word_prefix_exact _ _ _).mp ro
      change tail = middle ++ next at t
      cases same
      exact ⟨by rw [r,e1,t,e2,ok]; simp [List.append_assoc],w1,w2⟩
    · simp [ok] at eq
  · rintro ⟨r,w1,w2⟩
    have a : WordPrefix (out.family ++ (middle ++ (out.operation ++ finish)))
        out.family (middle ++ (out.operation ++ finish)) :=
      ⟨rfl,w1,canonical_ascii_words_only _ w1,by intro c t h; cases h; decide⟩
    have b : WordPrefix (out.operation ++ finish) out.operation finish :=
      ⟨rfl,w2,canonical_ascii_words_only _ w2,by intro c t h; cases h; decide⟩
    exact ⟨out.family ++ (middle ++ (out.operation ++ finish)),by simpa only [List.append_assoc] using r,
      (out.family,middle ++ (out.operation ++ finish)),(word_prefix_exact _ _ _).mpr a,
      out.operation ++ finish,rfl,(out.operation,finish),(word_prefix_exact _ _ _).mpr b,by cases out; simp⟩

def fromDeclaredAct (declaration body : Bytes) (bodyWindow : Range) (f o : Bytes) : Bool :=
  match readAct declaration with
  | none => false
  | some d => checkKnownBody body bodyWindow [(builtOperation d.family d.operation).key] (.direct0 f o)

theorem declared_and_called_operation_must_match_from_raw_inputs
    (declaration body : Bytes) (w : Range) (f o : Bytes) :
    fromDeclaredAct declaration body w f o = true ↔
      CanonicalAct declaration ⟨f,o⟩ ∧ BodyOriginWritten body w (.direct0 f o) := by
  cases e : readAct declaration with
  | none =>
    have no : ¬CanonicalAct declaration ⟨f,o⟩ := by
      intro h
      have bad := (reads_exact_canonical_act _ _).mpr h
      simp [e] at bad
    simp [fromDeclaredAct,e,no]
  | some d =>
    cases d with
    | mk a b =>
      have is := (reads_exact_canonical_act _ _).mp e
      constructor
      · intro h
        obtain ⟨written,contains⟩ := (body_and_exact_known_operation_check _ _ _ _).mp (by
          simpa [fromDeclaredAct,e] using h)
        have membership := contains (builtOperation f o) (by simp [bodyRow])
        have keyEq : (builtOperation f o).key = (builtOperation a b).key := by simpa using membership
        have fe := congrArg (fun key => key.family) keyEq
        have oe := congrArg (fun key => key.operation) keyEq
        change f = a at fe
        change o = b at oe
        exact ⟨by simpa [fe,oe] using is,written⟩
      · rintro ⟨declared,written⟩
        have eq := Option.some.inj (e.symm.trans ((reads_exact_canonical_act _ _).mpr declared))
        cases eq
        simp [fromDeclaredAct,e,body_and_exact_known_operation_check,written,bodyRow]

theorem original_declaration_retains_both_name_windows (raw : Bytes) (d : PlainAct)
    (h : CanonicalAct raw d) :
    originalSlice raw ⟨start.length,start.length+d.family.length⟩ = d.family ∧
      originalSlice raw ⟨start.length+d.family.length+middle.length,
        start.length+d.family.length+middle.length+d.operation.length⟩ = d.operation := by
  obtain ⟨form,_,_⟩ := h
  constructor
  · rw [form]
    simpa only [List.append_assoc] using
      (middle_original_slice start d.family (middle ++ d.operation ++ finish))
  · rw [form]
    simpa only [List.append_assoc,List.length_append,Nat.add_assoc] using
      (middle_original_slice (start ++ d.family ++ middle) d.operation finish)

theorem declared_and_called_names_have_four_original_byte_windows
    (declaration body : Bytes) (w : Range) (f o : Bytes)
    (accepted : fromDeclaredAct declaration body w f o = true) :
    (originalSlice declaration ⟨start.length,start.length+f.length⟩ = f ∧
      originalSlice declaration ⟨start.length+f.length+middle.length,
        start.length+f.length+middle.length+o.length⟩ = o) ∧
    (originalSlice body ⟨w.lo,w.lo+f.length⟩ = f ∧
      originalSlice body ⟨w.lo+f.length+2,w.lo+f.length+2+o.length⟩ = o) := by
  obtain ⟨written,bodyW⟩ :=
    (declared_and_called_operation_must_match_from_raw_inputs _ _ _ _ _).mp accepted
  exact ⟨original_declaration_retains_both_name_windows _ _ written,
    exact_names_are_at_the_original_family_and_operation_byte_windows _ _ _ _ bodyW⟩

#print axioms strip_exact
#print axioms canonical_ascii_words_only
#print axioms reads_exact_canonical_act
#print axioms declared_and_called_operation_must_match_from_raw_inputs
#print axioms original_declaration_retains_both_name_windows
#print axioms declared_and_called_names_have_four_original_byte_windows
end Dots.I134.C671
