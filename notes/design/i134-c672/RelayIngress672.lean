import RelayInitializer672
import SourceRow672

namespace Dots.I134.C672.Ingress
open Dots.I134.C672 Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def wordsOf (b : Block) : Bytes := b.text.toUTF8.data.toList

def readNominal (name : Bytes) (b : Block) : Option (Block × Relay.Header) := do
  let h ← Relay.read (wordsOf b)
  if h.nominal = name then some (b,h) else none

def readNamedInitializer (name : Bytes) (b : Block) : Option (Block × Initializer.Initializer) := do
  let i ← Initializer.read (wordsOf b)
  if i.name = name then some (b,i) else none

structure Ingress where
  headerBlock : Block
  initializerBlock : Block
  header : Relay.Header
  initializer : Initializer.Initializer
  bindingRow : Row.Receipt

def unique : List α → Option α
  | [a] => some a
  | _ => none

theorem unique_exact (xs : List α) (a : α) : unique xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [unique]
  | cons b more =>
    cases more <;> simp [unique]

def read (files : List OriginalFile) (path : String) (target : Bytes) : Option Ingress := do
  let repo ← readEntry files path
  let i ← unique (repo.core.filterMap (readNamedInitializer target))
  let h ← unique (repo.core.filterMap (readNominal i.2.nominal))
  if Initializer.consistent h.2 i.2 then
    let row ← Row.infer files path i.2.function
    return ⟨h.1,i.1,h.2,i.2,row⟩
  else none

theorem exact_header_member (n : Bytes) (bs : List Block) (b : Block) (h : Relay.Header) :
    (b,h) ∈ bs.filterMap (readNominal n) ↔
    b ∈ bs ∧ Relay.Written (wordsOf b) h ∧ h.nominal = n := by
  constructor
  · intro found
    obtain ⟨orig,mem,pair⟩ := List.mem_filterMap.mp found
    obtain ⟨x,rd,ans⟩ := Option.bind_eq_some_iff.mp pair
    by_cases same : x.nominal = n
    · have eq : (orig,x) = (b,h) := by simpa [same] using ans
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨mem,(Relay.read_exact _ _).mp rd,same⟩
    · simp [same] at ans
  · rintro ⟨mem,rel,eq⟩
    exact List.mem_filterMap.mpr ⟨b,mem,by simp [readNominal,(Relay.read_exact _ _).mpr rel,eq]⟩

theorem exact_initializer_member (n : Bytes) (bs : List Block) (b : Block) (i : Initializer.Initializer) :
    (b,i) ∈ bs.filterMap (readNamedInitializer n) ↔
    b ∈ bs ∧ Initializer.Written (wordsOf b) i ∧ i.name = n := by
  constructor
  · intro found
    obtain ⟨orig,mem,pair⟩ := List.mem_filterMap.mp found
    obtain ⟨x,rd,ans⟩ := Option.bind_eq_some_iff.mp pair
    by_cases same : x.name = n
    · have eq : (orig,x) = (b,i) := by simpa [same] using ans
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨mem,(Initializer.read_exact _ _).mp rd,same⟩
    · simp [same] at ans
  · rintro ⟨mem,rel,eq⟩
    exact List.mem_filterMap.mpr ⟨b,mem,by simp [readNamedInitializer,(Initializer.read_exact _ _).mpr rel,eq]⟩

theorem accepted_ingress_has_original_nominal_field_and_function_row (files : List OriginalFile)
    (path : String) (target : Bytes) (out : Ingress) (accepted : read files path target = some out) :
    ∃ scope, EntryReadWritten files path scope ∧
      IsOriginalBlock scope.file out.headerBlock ∧ IsOriginalBlock scope.file out.initializerBlock ∧
      Relay.Written (wordsOf out.headerBlock) out.header ∧
      Initializer.Written (wordsOf out.initializerBlock) out.initializer ∧
      out.initializer.name = target ∧ out.initializer.nominal = out.header.nominal ∧
      out.initializer.field = out.header.field ∧ Row.SourceReceipt files path out.initializer.function out.bindingRow := by
  unfold read at accepted
  obtain ⟨scope,entry,remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ini,pi,rest⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨head,ph,tail⟩ := Option.bind_eq_some_iff.mp rest
  by_cases agrees : Initializer.consistent head.2 ini.2 = true
  · simp only [agrees,ite_true] at tail
    obtain ⟨visibleRow,exactRow,done⟩ := Option.bind_eq_some_iff.mp tail
    change some (Ingress.mk head.1 ini.1 head.2 ini.2 visibleRow) = some out at done
    have outEq := Option.some.inj done
    subst out
    have initOnly := (unique_exact _ _).mp pi
    have headOnly := (unique_exact _ _).mp ph
    have hasInitializer := (exact_initializer_member target scope.core ini.1 ini.2).mp (by simp [initOnly])
    have hasHeader := (exact_header_member ini.2.nominal scope.core head.1 head.2).mp (by simp [headOnly])
    have source := (direct_entry_exact _ _ _).mp entry
    obtain ⟨blocks,partition,_,core⟩ := source.2.2.1
    have exactBlock : ∀ b ∈ scope.core, IsOriginalBlock scope.file b := by
      intro b m
      rw [core] at m
      exact readOriginalBlocks_authentic ((original_blocks_exact _ _).mpr partition) (List.drop_subset _ _ m)
    obtain ⟨sameNom,sameField⟩ := (Initializer.exact_nominal_and_field_not_just_compatible_expression _ _).mp agrees
    exact ⟨scope,source,exactBlock _ hasHeader.1,exactBlock _ hasInitializer.1,hasHeader.2.1,
      hasInitializer.2.1,hasInitializer.2.2,sameNom,sameField,(Row.infer_source_exact _ _ _ _).mp exactRow⟩
  · simp [agrees] at tail

#print axioms unique_exact
#print axioms exact_header_member
#print axioms exact_initializer_member
#print axioms accepted_ingress_has_original_nominal_field_and_function_row
end Dots.I134.C672.Ingress
