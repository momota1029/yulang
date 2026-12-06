import ExactFieldBridge668

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask

abbrev Bytes := List UInt8

def reserved (s : Bytes) : Bool :=
  [[105,102],[99,97,115,101],[99,97,116,99,104],[101,108,115,101]].contains s

def goodWord (s : Bytes) : Bool :=
  match s with
  | [] => false
  | c::cs => identStart c && cs.all asciiFieldByte && !reserved s

def OrdinaryWord (s : Bytes) : Prop :=
  ∃ c cs, s = c::cs ∧ identStart c = true ∧
    (∀ b ∈ cs, asciiFieldByte b = true) ∧ reserved s = false

theorem word_exact (s : Bytes) : goodWord s = true ↔ OrdinaryWord s := by
  cases s with
  | nil => simp [goodWord,OrdinaryWord]
  | cons c cs => simp [goodWord,OrdinaryWord,Bool.and_eq_true,List.all_eq_true,and_assoc]

def readWord (s : Bytes) : Option (Bytes × Bytes) :=
  let pre := s.takeWhile asciiFieldByte
  if goodWord pre then some (pre,s.dropWhile asciiFieldByte) else none

def WordPrefix (s a b : Bytes) : Prop :=
  s = a++b ∧ OrdinaryWord a ∧
    (∀ c ∈ a, asciiFieldByte c = true) ∧
    ∀ c t, b = c::t → asciiFieldByte c = false

theorem all_taken (p : UInt8 → Bool) (s : Bytes) :
    ∀ x ∈ s.takeWhile p, p x = true := by
  induction s with
  | nil => simp
  | cons a as ih =>
    intro x hx
    by_cases e : p a = true
    · have g : x = a ∨ x ∈ as.takeWhile p := by simpa [e] using hx
      rcases g with rfl|h
      · exact e
      · exact ih x h
    · have f : p a = false := Bool.eq_false_iff.mpr e
      simp [f] at hx

theorem next_not_taken (p : UInt8 → Bool) (s : Bytes) :
    ∀ c t, s.dropWhile p = c::t → p c = false := by
  induction s with
  | nil => simp
  | cons a as ih =>
    intro c t h
    by_cases e : p a = true
    · exact ih c t (by simpa [e] using h)
    · have f : p a = false := Bool.eq_false_iff.mpr e
      have pair : a = c ∧ as = t := by simpa [f] using h
      exact pair.1 ▸ f

theorem take_drop_exact (p : UInt8 → Bool) (a b : Bytes)
    (good : ∀ c ∈ a, p c = true) (tail : ∀ c t, b = c::t → p c = false) :
    (a++b).takeWhile p = a ∧ (a++b).dropWhile p = b := by
  induction a with
  | nil =>
    cases b with
    | nil => simp
    | cons c t => simp [tail c t rfl]
  | cons c cs ih =>
    have e := good c (by simp)
    have f := ih (fun x hx => good x (by simp [hx]))
    simp [e,f.1,f.2]

theorem word_prefix_exact (s a b : Bytes) :
    readWord s = some (a,b) ↔ WordPrefix s a b := by
  constructor
  · intro h
    unfold readWord at h
    dsimp at h
    split at h
    · rename_i e
      have pair := Option.some.inj h
      cases pair
      exact ⟨List.takeWhile_append_dropWhile.symm,(word_exact _).mp e,all_taken _ _,next_not_taken _ _⟩
    · contradiction
  · rintro ⟨rfl,g,e,f⟩
    have k := take_drop_exact asciiFieldByte a b e f
    simp [readWord,k.1,k.2,(word_exact _).mpr g]

inductive Atom where
  | bare (word : Bytes)
  | qualified (path name : Bytes)
  deriving DecidableEq, Repr

def readAfter (a : Bytes) : Bytes → Option (Atom × Bytes)
  | 58::58::m => (readWord m).map (fun pair => (.qualified a pair.1,pair.2))
  | t => some (.bare a,t)

def readAtom (s : Bytes) : Option (Atom × Bytes) :=
  (readWord s).bind (fun x => readAfter x.1 x.2)

def ScopeSeparates (r : Bytes) : Prop := ∀ m, r ≠ (58::58::m)

inductive AtomPrefix : Bytes → Atom → Bytes → Prop
  | bare {s a r} : WordPrefix s a r → ScopeSeparates r → AtomPrefix s (.bare a) r
  | qualified {s a m b r} : WordPrefix s a (58::58::m) → WordPrefix m b r →
      AtomPrefix s (.qualified a b) r

theorem atom_prefix_exact (s : Bytes) (a : Atom) (b : Bytes) :
    readAtom s = some (a,b) ↔ AtomPrefix s a b := by
  constructor
  · intro h
    unfold readAtom at h
    obtain ⟨⟨w,r⟩,p,q⟩ := Option.bind_eq_some_iff.mp h
    have first := (word_prefix_exact _ _ _).mp p
    change readAfter w r = some (a,b) at q
    unfold readAfter at q
    split at q
    · rename_i m
      obtain ⟨⟨t,end'⟩,zz,e⟩ := Option.map_eq_some_iff.mp q
      cases e
      exact .qualified first ((word_prefix_exact _ _ _).mp zz)
    · rename_i no
      have eq := Option.some.inj q
      cases eq
      exact .bare first no
  · intro h
    cases h with
    | bare source sep =>
      unfold readAtom
      rw [(word_prefix_exact _ _ _).mpr source]
      change readAfter _ b = some _
      unfold readAfter
      split
      · rename_i x
        exact False.elim (sep x rfl)
      · rfl
    | qualified first second =>
      simp [readAtom,readAfter,(word_prefix_exact _ _ _).mpr first,(word_prefix_exact _ _ _).mpr second]

#print axioms word_exact
#print axioms all_taken
#print axioms next_not_taken
#print axioms take_drop_exact
#print axioms word_prefix_exact
#print axioms atom_prefix_exact

end Dots.I137.C669
