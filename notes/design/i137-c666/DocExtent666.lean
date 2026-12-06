import DocJudge666

namespace Dots.I137.C666.DocJudge

/-- Physical line ends are LF and CRLF. A bare CR is body text in this
particular document judge, unlike the ordinary line-comment body loop. -/
def splitPhysical : List Char → List Char × List Char
  | [] => ([],[])
  | c::cs =>
      if newlineHead (c::cs) then ([],c::cs)
      else let p := splitPhysical cs; (c::p.1,p.2)

theorem physical_parts_conserve (source : List Char) :
    (splitPhysical source).1 ++ (splitPhysical source).2 = source := by
  induction source with
  | nil => rfl
  | cons c cs ih =>
    cases h : newlineHead (c::cs) <;> simp [splitPhysical,h,ih]

theorem physical_remainder_is_break_or_eof (source : List Char) :
    (splitPhysical source).2 = [] ∨ newlineHead (splitPhysical source).2 = true := by
  induction source with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    cases h : newlineHead (c::cs) <;> simp [splitPhysical,h,ih]

theorem no_lf_in_document_body (source : List Char) :
    '\n' ∉ (splitPhysical source).1 := by
  induction source with
  | nil => simp [splitPhysical]
  | cons c cs ih =>
    by_cases h : newlineHead (c::cs) = true
    · simp [splitPhysical,h]
    · have nc : '\n' ≠ c := by
        intro e
        rw [← e] at h
        exact h rfl
      simp [splitPhysical,h,nc,ih]

structure LineExtent where
  marker : Marker
  bodyLo : Nat
  bodyHi : Nat
  endLo : Nat
  endHi : Nat
  deriving DecidableEq, Repr

def utf8Width (s : List Char) : Nat := (String.ofList s).utf8ByteSize

def lineExtent (s : List Char) (origin : Nat) : Option LineExtent := do
  let m ← full s origin (.lineStart 0)
  if m.kind = .line then
    let body := (splitPhysical (s.drop 2)).1
    let z := origin+2+utf8Width body
    some ⟨m,origin+2,z,z,z⟩
  else none

theorem confirmed_line_extent (s : List Char) (origin : Nat)
    (m : Marker) (h : full s origin (.lineStart 0) = some m) (line : m.kind = .line) :
    lineExtent s origin =
      some ⟨m,origin+2,
        origin+2+utf8Width (splitPhysical (s.drop 2)).1,
        origin+2+utf8Width (splitPhysical (s.drop 2)).1,
        origin+2+utf8Width (splitPhysical (s.drop 2)).1⟩ := by
  simp [lineExtent,h,line]

theorem line_extents_do_not_own_the_break (s : List Char) (origin : Nat) (ext : LineExtent)
    (result : lineExtent s origin = some ext) :
    ext.endLo = ext.endHi ∧ ext.bodyHi = ext.endLo ∧
      ext.bodyLo = origin+2 ∧ ext.marker.kind = .line := by
  cases h : full s origin (.lineStart 0) with
  | none => simp [lineExtent,h] at result
  | some m =>
    by_cases line : m.kind = .line
    · rw [confirmed_line_extent s origin m h line,Option.some.injEq] at result
      subst ext
      exact ⟨rfl,rfl,rfl,line⟩
    · simp [lineExtent,h,line] at result

#print axioms physical_parts_conserve
#print axioms physical_remainder_is_break_or_eof
#print axioms no_lf_in_document_body
#print axioms confirmed_line_extent
#print axioms line_extents_do_not_own_the_break
end Dots.I137.C666.DocJudge
