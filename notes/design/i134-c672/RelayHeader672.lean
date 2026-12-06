import CanonicalBinding672

namespace Dots.I134.C672.Relay
open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def lead := bytes "struct "
def binderIntro := bytes " '"
def fieldIntro := bytes " { "
def rowIntro := bytes ": () -> ['"
def endText := bytes "] bool }"

structure Header where
  nominal : Bytes
  parameter : Bytes
  field : Bytes
  deriving DecidableEq, Repr

def headOfParameter (h : Header) : Bytes := lead ++ h.nominal ++ binderIntro
def headOfField (h : Header) : Bytes := headOfParameter h ++ h.parameter ++ fieldIntro
def headOfRetRow (h : Header) : Bytes := headOfField h ++ h.field ++ rowIntro

def Written (raw : Bytes) (h : Header) : Prop :=
  raw = headOfRetRow h ++ h.parameter ++ endText ∧
  OrdinaryWord h.nominal ∧ OrdinaryWord h.parameter ∧ OrdinaryWord h.field

def read (raw : Bytes) : Option Header := do
  let rest ← strip lead raw
  let (nom,tail) ← readWord rest
  let afterNom ← strip binderIntro tail
  let (binder,tail) ← readWord afterNom
  let afterBinder ← strip fieldIntro tail
  let (field,tail) ← readWord afterBinder
  let afterField ← strip rowIntro tail
  let (use',done) ← readWord afterField
  if done = endText ∧ binder = use' then some ⟨nom,binder,field⟩ else none

theorem read_exact (raw : Bytes) (result : Header) :
    read raw = some result ↔ Written raw result := by
  unfold read
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,strip_exact]
  constructor
  · rintro ⟨s,rawEq,⟨nom,tail⟩,nr,b,beginBinder,⟨binder,bt⟩,br,cf,beginField,
      ⟨field,ft⟩,fr,cr,beginRow,⟨use',ending⟩,ur,h⟩
    by_cases final : ending = endText ∧ binder = use'
    · have eq : Header.mk nom binder field = result := by simpa [final] using h
      cases eq
      obtain ⟨nEq,nWord,_⟩ := (word_prefix_exact _ _ _).mp nr
      obtain ⟨bEq,bWord,_⟩ := (word_prefix_exact _ _ _).mp br
      obtain ⟨fEq,fWord,_⟩ := (word_prefix_exact _ _ _).mp fr
      obtain ⟨uEq,_,_⟩ := (word_prefix_exact _ _ _).mp ur
      change tail = binderIntro ++ b at beginBinder
      change bt = fieldIntro ++ cf at beginField
      change ft = rowIntro ++ cr at beginRow
      refine ⟨?_,nWord,bWord,fWord⟩
      rw [rawEq,nEq,beginBinder,bEq,beginField,fEq,beginRow,uEq,final.1,← final.2]
      simp [headOfRetRow,headOfField,headOfParameter,List.append_assoc]
    · simp [final] at h
  · rintro ⟨form,n,b,f⟩
    let tail4 := endText
    let raw4 := result.parameter ++ tail4
    let tail3 := rowIntro ++ raw4
    let raw3 := result.field ++ tail3
    let tail2 := fieldIntro ++ raw3
    let raw2 := result.parameter ++ tail2
    let tail1 := binderIntro ++ raw2
    let raw1 := result.nominal ++ tail1
    have p4 : WordPrefix raw4 result.parameter tail4 :=
      ⟨rfl,b,canonical_ascii_words_only _ b,by intro c t a; dsimp only [tail4] at a; cases a; decide⟩
    have p3 : WordPrefix raw3 result.field tail3 :=
      ⟨rfl,f,canonical_ascii_words_only _ f,by intro c t a; dsimp only [tail3] at a; cases a; decide⟩
    have p2 : WordPrefix raw2 result.parameter tail2 :=
      ⟨rfl,b,canonical_ascii_words_only _ b,by intro c t a; dsimp only [tail2] at a; cases a; decide⟩
    have p1 : WordPrefix raw1 result.nominal tail1 :=
      ⟨rfl,n,canonical_ascii_words_only _ n,by intro c t a; dsimp only [tail1] at a; cases a; decide⟩
    refine ⟨raw1,?_,(result.nominal,tail1),(word_prefix_exact _ _ _).mpr p1,raw2,rfl,
      (result.parameter,tail2),(word_prefix_exact _ _ _).mpr p2,raw3,rfl,
      (result.field,tail3),(word_prefix_exact _ _ _).mpr p3,raw4,rfl,
      (result.parameter,tail4),(word_prefix_exact _ _ _).mpr p4,?_⟩
    · simpa only [headOfRetRow,headOfField,headOfParameter,raw1,tail1,raw2,tail2,raw3,tail3,
        raw4,tail4,List.append_assoc] using form
    · cases result
      simp only [tail4, and_self, eq_self, ite_true]

def parameterWindow (h : Header) : Range :=
  let lo := (headOfParameter h).length
  ⟨lo,lo+h.parameter.length⟩

def returnRowWindow (h : Header) : Range :=
  let lo := (headOfRetRow h).length
  ⟨lo,lo+h.parameter.length⟩

theorem two_physical_windows_preserve_the_same_declared_row_name (raw : Bytes)
    (h : Header) (w : Written raw h) :
    originalSlice raw (parameterWindow h) = h.parameter ∧
      originalSlice raw (returnRowWindow h) = h.parameter := by
  obtain ⟨eq,_,_,_⟩ := w
  rw [eq]
  constructor
  · simpa only [headOfRetRow,headOfField,parameterWindow,List.append_assoc] using
      (middle_original_slice (headOfParameter h) h.parameter
        (fieldIntro ++ h.field ++ rowIntro ++ h.parameter ++ endText))
  · exact middle_original_slice (headOfRetRow h) h.parameter endText

theorem declared_binder_and_its_return_row_are_disjoint (h : Header) :
    (parameterWindow h).hi < (returnRowWindow h).lo := by
  simp only [parameterWindow,returnRowWindow,headOfRetRow,headOfField,List.length_append]
  have a : 0 < rowIntro.length := by decide
  omega

#print axioms read_exact
#print axioms two_physical_windows_preserve_the_same_declared_row_name
#print axioms declared_binder_and_its_return_row_are_disjoint
end Dots.I134.C672.Relay
