import RelayHeader672

namespace Dots.I134.C672.Initializer
open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask
open Dots.I134.C672.Relay (bytes)

def intro := bytes "my "
def afterBinder := bytes " = "
def afterNominal := bytes " { "
def afterField := bytes ": "
def ending := bytes " }"

structure Initializer where
  name : Bytes
  nominal : Bytes
  field : Bytes
  function : Bytes
  deriving DecidableEq, Repr

def Written (raw : Bytes) (i : Initializer) : Prop :=
  raw = intro ++ i.name ++ afterBinder ++ i.nominal ++ afterNominal ++ i.field ++ afterField ++ i.function ++ ending ∧
    OrdinaryWord i.name ∧ OrdinaryWord i.nominal ∧ OrdinaryWord i.field ∧ OrdinaryWord i.function

def read (raw : Bytes) : Option Initializer := do
  let r ← strip intro raw
  let (b,t₁) ← readWord r
  let r ← strip afterBinder t₁
  let (n,t₂) ← readWord r
  let r ← strip afterNominal t₂
  let (f,t₃) ← readWord r
  let r ← strip afterField t₃
  let (fn,t₄) ← readWord r
  if t₄ = ending then some ⟨b,n,f,fn⟩ else none

theorem read_exact (raw : Bytes) (i : Initializer) :
    read raw = some i ↔ Written raw i := by
  unfold read
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,strip_exact]
  constructor
  · rintro ⟨s,first,⟨b,t₁⟩,p₁,s₂,m₁,⟨n,t₂⟩,p₂,s₃,m₂,⟨f,t₃⟩,p₃,s₄,m₃,⟨fn,t₄⟩,p₄,e⟩
    by_cases last : t₄ = ending
    · have eq : Initializer.mk b n f fn = i := by simpa [last] using e
      cases eq
      obtain ⟨a₁,w₁,_⟩ := (word_prefix_exact _ _ _).mp p₁
      obtain ⟨a₂,w₂,_⟩ := (word_prefix_exact _ _ _).mp p₂
      obtain ⟨a₃,w₃,_⟩ := (word_prefix_exact _ _ _).mp p₃
      obtain ⟨a₄,w₄,_⟩ := (word_prefix_exact _ _ _).mp p₄
      change t₁ = afterBinder ++ s₂ at m₁
      change t₂ = afterNominal ++ s₃ at m₂
      change t₃ = afterField ++ s₄ at m₃
      refine ⟨?_,w₁,w₂,w₃,w₄⟩
      rw [first,a₁,m₁,a₂,m₂,a₃,m₃,a₄,last]
      simp [List.append_assoc]
    · simp [last] at e
  · rintro ⟨e,b,n,f,fn⟩
    let t₄ := ending
    let r₄ := i.function ++ t₄
    let t₃ := afterField ++ r₄
    let r₃ := i.field ++ t₃
    let t₂ := afterNominal ++ r₃
    let r₂ := i.nominal ++ t₂
    let t₁ := afterBinder ++ r₂
    let r₁ := i.name ++ t₁
    have v₄ : WordPrefix r₄ i.function t₄ :=
      ⟨rfl,fn,canonical_ascii_words_only _ fn,by intro c t x; dsimp only [t₄] at x; cases x; decide⟩
    have v₃ : WordPrefix r₃ i.field t₃ :=
      ⟨rfl,f,canonical_ascii_words_only _ f,by intro c t x; dsimp only [t₃] at x; cases x; decide⟩
    have v₂ : WordPrefix r₂ i.nominal t₂ :=
      ⟨rfl,n,canonical_ascii_words_only _ n,by intro c t x; dsimp only [t₂] at x; cases x; decide⟩
    have v₁ : WordPrefix r₁ i.name t₁ :=
      ⟨rfl,b,canonical_ascii_words_only _ b,by intro c t x; dsimp only [t₁] at x; cases x; decide⟩
    refine ⟨r₁,?_,(i.name,t₁),(word_prefix_exact _ _ _).mpr v₁,r₂,rfl,(i.nominal,t₂),
      (word_prefix_exact _ _ _).mpr v₂,r₃,rfl,(i.field,t₃),(word_prefix_exact _ _ _).mpr v₃,
      r₄,rfl,(i.function,t₄),(word_prefix_exact _ _ _).mpr v₄,?_⟩
    · simpa only [r₁,t₁,r₂,t₂,r₃,t₃,r₄,t₄,List.append_assoc] using e
    · cases i
      simp only [t₄,ite_true]

def consistent (h : Dots.I134.C672.Relay.Header) (i : Initializer) : Bool :=
  i.nominal == h.nominal && i.field == h.field

theorem exact_nominal_and_field_not_just_compatible_expression
    (h : Dots.I134.C672.Relay.Header) (i : Initializer) :
    consistent h i = true ↔ i.nominal = h.nominal ∧ i.field = h.field := by
  simp [consistent]

def fnWindow (i : Initializer) : Range :=
  let lead := intro ++ i.name ++ afterBinder ++ i.nominal ++ afterNominal ++ i.field ++ afterField
  ⟨lead.length,lead.length+i.function.length⟩

theorem initialized_function_preserves_original_name_window
    (raw : Bytes) (i : Initializer) (h : Written raw i) :
    originalSlice raw (fnWindow i) = i.function := by
  rw [h.1]
  exact middle_original_slice _ _ _

#print axioms read_exact
#print axioms exact_nominal_and_field_not_just_compatible_expression
#print axioms initialized_function_preserves_original_name_window
end Dots.I134.C672.Initializer
