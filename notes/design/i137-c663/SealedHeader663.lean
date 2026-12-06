import Yulang.I137C662Seal
import EffectiveTable663

namespace SealedHeader663

open I137Header662 EffectiveTable663

/-- Restricted byte-zero path: first token is a maximal ASCII word.
The real lexer has Unicode and suffix forms; space after this particular
word excludes either extension and does not enter operator lookup. -/
def takeWord (cs : List Char) : String × List Char :=
  let use := I137Terminal661.nameTail
  (String.ofList (cs.takeWhile use),cs.dropWhile use)

def potentialUse (s : String) : Bool :=
  ["use","my","our","pub"].contains s

def potentialOp (s : String) : Bool :=
  ["prefix","infix","suffix","nullfix","my","our","pub","lazy"].contains s

def potentialDoc (s : String) : Bool := s.startsWith "--"

structure Preamble where
  coverageEnd : Nat
  imports : List String
  localDecls : List Capability

/-- Only the first-token terminal decision is translated; it neither
scans arbitrary header facts nor reads additional modules as imports. -/
def stopOnOrdinaryFirstWord (cs : List Char) : Option Preamble :=
  let (word, _) := takeWord cs
  if word.isEmpty || potentialUse word || potentialOp word || potentialDoc word then none
  else some ⟨0,[],[]⟩

theorem sealed_head_exact (cs : List Char) (written : WrittenSeal cs) :
    ∃ r, takeWord cs = ("mod",' '::r) := by
  obtain ⟨c,nm,tail,_,_,eq⟩ := written
  rw [eq]
  refine ⟨c::(nm ++ [';','\n'] ++ tail),?_⟩
  rfl

theorem sealed_no_local_facts (cs : List Char) (sealOK : readSeal cs = true) :
    stopOnOrdinaryFirstWord cs = some ⟨0,[],[]⟩ := by
  obtain ⟨r,e⟩ := sealed_head_exact _ ((read_seal_iff _).mp sealOK)
  unfold stopOnOrdinaryFirstWord
  rw [e]
  have test :
      ("mod".isEmpty || potentialUse "mod" || potentialOp "mod" || potentialDoc "mod") = false := by
    decide +kernel
  simp [test]

/-- Any continuation after the canonical first module line has the
same decoded first stop and local table (including later declarations).
An independent imported context can still supply arbitrary operators. -/
theorem source_seal_with_empty_imports663 (cs : List Char) (sealOK : readSeal cs = true) :
    (stopOnOrdinaryFirstWord cs).bind (fun p => assemble [] p.localDecls) = some empty := by
  rw [sealed_no_local_facts _ sealOK]
  rfl

theorem late_source_text_cannot_cancel_an_imported_capability
    (cs : List Char) (sealOK : readSeal cs = true) (is : List Capability)
    (k : Key) (c : Capability) (found : is.find? (·.key == k) = some c)
    (t : Table) (ready : (stopOnOrdinaryFirstWord cs).bind
      (fun p => assemble is p.localDecls) = some t) : t k = some c := by
  rw [sealed_no_local_facts _ sealOK,Option.bind_some] at ready
  exact exact_imported_site_wins is [] t k ready found

end SealedHeader663

#print axioms SealedHeader663.sealed_head_exact
#print axioms SealedHeader663.sealed_no_local_facts
#print axioms SealedHeader663.source_seal_with_empty_imports663
#print axioms SealedHeader663.late_source_text_cannot_cancel_an_imported_capability
