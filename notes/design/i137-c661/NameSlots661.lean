import Yulang.I137C661TokenLex

namespace I137Terminal661

/-- Optional candidate for a more accurate scope: a lexically identifier-
shaped field following the fixed dot is a distinct slot from a NUD
ordinary argument. No production or canonical guard changes here. -/
def SlotWritten (xs : List Token) : Prop :=
  ∃ n m r a, xs = writtenTokens n m r a ∧ plainName n = true ∧ Receiver r ∧ Ordinary a

def readsSlots (xs : List Token) : Bool :=
  (decompose xs).any (fun p => plainName p.binding && readsReceiver p.recv && readsOrdinary p.arg)

theorem slot_terminal_exact (xs : List Token) : readsSlots xs = true ↔ SlotWritten xs := by
  constructor
  · intro h
    cases e : decompose xs with
    | none => simp [readsSlots,e] at h
    | some p =>
      have w : (plainName p.binding = true ∧ readsReceiver p.recv = true) ∧
          readsOrdinary p.arg = true := by
        simpa only [readsSlots,e,Option.any_some,Bool.and_eq_true] using h
      exact ⟨p.binding,p.method,p.recv,p.arg,decompose_sound e,w.1.1,
        (receiver_exact _).mp w.1.2,(ordinary_exact _).mp w.2⟩
  · rintro ⟨n,m,r,a,rfl,hn,hr,ha⟩
    simp [readsSlots,decompose_complete n m r a hr ha,hn,
      (receiver_exact _).mpr hr,(ordinary_exact _).mpr ha]

def SlotLineWritten (s : String) : Prop :=
  ∃ ts, Lexed s.toList ts ∧ SlotWritten ts
def readsSlotLine (s : String) : Bool := (tokenize s.length s.toList).any readsSlots

theorem slot_line_exact (s : String) : readsSlotLine s = true ↔ SlotLineWritten s := by
  unfold readsSlotLine SlotLineWritten
  rw [← String.length_toList]
  constructor
  · intro h
    cases e : tokenize s.toList.length s.toList with
    | none => simp [e] at h
    | some ts => exact ⟨ts,(tokenizer_exact _ _).mp e,
        (slot_terminal_exact _).mp (by simpa only [e,Option.any_some] using h)⟩
  · rintro ⟨ts,l,w⟩
    rw [(tokenizer_exact _ _).mpr l]
    exact (slot_terminal_exact _).mpr w

/-- A false rejection candidate in the first C661 envelope. The spelling
`if` after a fixed dot is treated as a field-name word, not as an
expression terminator. The actual Rust comparison remains necessary. -/
theorem contextual_field_stays_separate661 :
    SlotLineWritten "my answer = ({slot: wind released}).if (cobalt::blue)" ∧
    ¬ ByteLineWritten "my answer = ({slot: wind released}).if (cobalt::blue)" ∧
    ¬ SlotLineWritten "my answer = ({slot: wind released}).if (if else)" := by
  refine ⟨(slot_line_exact _).mp rfl,?_,?_⟩
  · intro h
    have e := (written_line_exact _).mpr h
    change false = true at e
    contradiction
  · intro h
    have e := (slot_line_exact _).mpr h
    change false = true at e
    contradiction

#print axioms slot_terminal_exact
#print axioms slot_line_exact
#print axioms contextual_field_stays_separate661

end I137Terminal661
