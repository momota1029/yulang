import DeclaredOperation671

namespace Dots.I134.C672.Visibility
open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask

inductive Modifier where
  | our
  | pub
  deriving DecidableEq, Repr

def spelling : Modifier → Bytes
  | .our => [111,117,114]
  | .pub => [112,117,98]

def before := ([58,10,32,32,32,32] : Bytes)
def after := ([32] : Bytes)

def mid (m : Modifier) : Bytes := before ++ spelling m ++ after

theorem mid_length (m : Modifier) : (mid m).length = 10 := by cases m <;> rfl

def Canonical (raw : Bytes) (m : Modifier) (d : PlainAct) : Prop :=
  raw = start ++ d.family ++ mid m ++ d.operation ++ finish ∧
    OrdinaryWord d.family ∧ OrdinaryWord d.operation

def readWith (raw : Bytes) (m : Modifier) : Option PlainAct := do
  let rest ← strip start raw
  let (f,tail) ← readWord rest
  let next ← strip (mid m) tail
  let (o,end') ← readWord next
  if end' = finish then some ⟨f,o⟩ else none

theorem read_with_exact (raw : Bytes) (m : Modifier) (out : PlainAct) :
    readWith raw m = some out ↔ Canonical raw m out := by
  unfold readWith
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,strip_exact]
  constructor
  · rintro ⟨rest,r,⟨f,tail⟩,rf,next,t,⟨o,end'⟩,ro,eq⟩
    by_cases ok : end' = finish
    · have same := Option.some.inj (show some (PlainAct.mk f o) = some out by simpa [ok] using eq)
      obtain ⟨e1,w1,_⟩ := (word_prefix_exact _ _ _).mp rf
      obtain ⟨e2,w2,_⟩ := (word_prefix_exact _ _ _).mp ro
      change tail = mid m ++ next at t
      cases same
      exact ⟨by rw [r,e1,t,e2,ok]; simp [List.append_assoc],w1,w2⟩
    · simp [ok] at eq
  · rintro ⟨r,w1,w2⟩
    have a : WordPrefix (out.family ++ (mid m ++ (out.operation ++ finish)))
        out.family (mid m ++ (out.operation ++ finish)) :=
      ⟨rfl,w1,canonical_ascii_words_only _ w1,by
        intro c t h; cases m <;> cases h <;> decide⟩
    have b : WordPrefix (out.operation ++ finish) out.operation finish :=
      ⟨rfl,w2,canonical_ascii_words_only _ w2,by intro c t h; cases h; decide⟩
    exact ⟨out.family ++ (mid m ++ (out.operation ++ finish)),by simpa only [List.append_assoc] using r,
      (out.family,mid m ++ (out.operation ++ finish)),(word_prefix_exact _ _ _).mpr a,
      out.operation ++ finish,rfl,(out.operation,finish),(word_prefix_exact _ _ _).mpr b,by cases out; simp⟩

theorem modifier_exact_bytes (raw : Bytes) (m : Modifier) (d : PlainAct)
    (known : Canonical raw m d) :
    originalSlice raw ⟨start.length+d.family.length+before.length,
      start.length+d.family.length+before.length+(spelling m).length⟩ = spelling m := by
  obtain ⟨form,_,_⟩ := known
  rw [form]
  simpa only [mid,List.append_assoc,List.length_append,Nat.add_assoc] using
    (middle_original_slice (start ++ d.family ++ before) (spelling m) (after ++ d.operation ++ finish))

def familyRead (raw : Bytes) : Option Bytes := do
  let rest ← strip start raw
  let (name,_) ← readWord rest
  return name

theorem canonical_family_read (raw : Bytes) (m : Modifier) (d : PlainAct)
    (known : Canonical raw m d) : familyRead raw = some d.family := by
  obtain ⟨r,w,_⟩ := known
  let tail := mid m ++ d.operation ++ finish
  have pref : WordPrefix (d.family ++ tail) d.family tail := by
    refine ⟨rfl,w,canonical_ascii_words_only _ w,?_⟩
    intro c t h
    dsimp only [tail] at h
    cases m <;> cases h <;> decide
  have head : raw = start ++ (d.family ++ tail) := by
    simpa only [tail,List.append_assoc] using r
  simp [familyRead,(strip_exact _ _ _).mpr head,(word_prefix_exact _ _ _).mpr pref]

theorem only_one_modifier (raw : Bytes) (m n : Modifier) (d e : PlainAct)
    (a : Canonical raw m d) (b : Canonical raw n e) : m = n := by
  have f : d.family = e.family := Option.some.inj ((canonical_family_read _ _ _ a).symm.trans
    (canonical_family_read _ _ _ b))
  have i := modifier_exact_bytes _ _ _ a
  have j := modifier_exact_bytes _ _ _ b
  rw [f] at i
  cases m <;> cases n
  · rfl
  · have eq : spelling .our = spelling .pub := i.symm.trans j
    exact False.elim ((by decide : spelling .our ≠ spelling .pub) eq)
  · have eq : spelling .pub = spelling .our := i.symm.trans j
    exact False.elim ((by decide : spelling .pub ≠ spelling .our) eq)
  · rfl

def readMarked (raw : Bytes) : Option (Modifier × PlainAct) :=
  match readWith raw .our with
  | some d => some (.our,d)
  | none => (readWith raw .pub).map (fun d => (.pub,d))

theorem lexical_our_is_old_read (raw : Bytes) : readWith raw .our = readAct raw := rfl

theorem read_marked_exact (raw : Bytes) (m : Modifier) (d : PlainAct) :
    readMarked raw = some (m,d) ↔ Canonical raw m d := by
  cases e : readWith raw .our with
  | none =>
    cases m with
    | our =>
      have no : ¬ Canonical raw .our d := by
        intro has
        rw [← read_with_exact] at has
        rw [e] at has
        contradiction
      simp [readMarked,e,no]
    | pub => simp [readMarked,e,read_with_exact]
  | some got =>
    have actual := (read_with_exact raw .our got).mp e
    constructor
    · intro matched
      have eq : (Modifier.our,got) = (m,d) := by simpa [readMarked,e] using matched
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact actual
    · intro has
      have modEq := only_one_modifier raw _ _ got d actual has
      subst m
      have eq := Option.some.inj (e.symm.trans ((read_with_exact _ _ _).mpr has))
      simp [readMarked,e,eq]

#print axioms mid_length
#print axioms read_with_exact
#print axioms modifier_exact_bytes
#print axioms canonical_family_read
#print axioms only_one_modifier
#print axioms read_marked_exact
#print axioms lexical_our_is_old_read
end Dots.I134.C672.Visibility
