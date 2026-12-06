import MaskSet667

namespace Dots.I137.C667.Mask

structure Three where
  receiver : Range
  field : Range
  argument : Range
  deriving DecidableEq, Repr

def asciiFieldByte (x : UInt8) : Bool :=
  decide ((65 ≤ x.toNat ∧ x.toNat ≤ 90) ∨
    (97 ≤ x.toNat ∧ x.toNat ≤ 122) ∨ (48 ≤ x.toNat ∧ x.toNat ≤ 57) ∨ x = 95)

def horizontalByte (x : UInt8) : Bool := x == 32 || x == 9

def IntendedWindow (w : Range) (t : Three) : Prop :=
  w.lo < t.receiver.lo ∧ t.receiver.lo < t.receiver.hi ∧
  t.receiver.hi = t.field.lo ∧ t.field.lo < t.field.hi ∧
  t.field.hi < t.argument.lo ∧ t.argument.lo < t.argument.hi ∧ t.argument.hi = w.hi

/-- Byte-only fixture oracle: with an already selected outer receiver
opening, one unmasked )., a plain ASCII field spelling and horizontal
gap, report the three unparsed physical spans. It deliberately does not
establish syntax of the selected field or the argument contents. -/
def guardedAt (raw : List UInt8) (w : Range) (opener mark : Nat) (zones : List Range) :
    Option Three :=
  let needle : List UInt8 := [41,46]
  let nameStart := mark+2
  let nameLen := ((raw.drop nameStart).takeWhile asciiFieldByte).length
  let endField := nameStart+nameLen
  let gap := ((raw.drop endField).takeWhile horizontalByte).length
  let argStart := endField+gap
  if w.lo < opener ∧ opener < mark ∧ 0 < nameLen ∧ 0 < gap ∧ argStart<w.hi ∧
      w.hi ≤ raw.length ∧ opener < raw.length ∧
      raw[opener]? = some 40 ∧ raw[argStart]? = some 40 ∧ raw[w.hi-1]? = some 41 ∧
      decide (occursAt raw needle mark) = true ∧
      clearFor zones (candidateRange needle mark) = true
  then some ⟨⟨opener,mark+1⟩,⟨mark+1,endField⟩,⟨argStart,w.hi⟩⟩
  else none

theorem guarded_preserves_physical_order (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (t : Three)
    (h : guardedAt raw w opener mark zones = some t) : IntendedWindow w t := by
  unfold guardedAt at h
  dsimp at h
  split at h
  · rename_i evidence
    rcases evidence with ⟨low,m,word,gap,a,b,c,d,e,f,g,j⟩
    have exact := Option.some.inj h
    subst t
    unfold IntendedWindow
    dsimp
    exact ⟨low,by omega,rfl,by omega,by omega,a,rfl⟩
  · contradiction

theorem guarded_reports_only_clear_delimiter (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (t : Three)
    (h : guardedAt raw w opener mark zones = some t) :
    mark ∈ clearCandidates raw [41,46] zones := by
  unfold guardedAt at h
  dsimp at h
  split at h
  · rename_i evidence
    rcases evidence with ⟨a,b,c,d,e,f,g,i,j,k,matched,masked⟩
    exact (clear_candidates_exact _ _ _ _).mpr
      ⟨of_decide_eq_true matched,(clear_exact _ _).mp masked⟩
  · contradiction

theorem inside_delimiter_cannot_supply_spans (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (z : Range) (mem : z ∈ zones)
    (st : z.lo ≤ mark) (en : mark+2 ≤ z.hi) :
    guardedAt raw w opener mark zones = none := by
  cases h : guardedAt raw w opener mark zones with
  | none => rfl
  | some t =>
    have clear := (clear_candidates_exact _ _ _ _).mp
      (guarded_reports_only_clear_delimiter _ _ _ _ _ _ h)
    have c := clear.2 z mem
    change mark+2 ≤ z.lo ∨ z.hi ≤ mark at c
    rcases c with c|c <;> omega

theorem guarded_regions_cannot_shift_field_start (raw : List UInt8) (w : Range)
    (opener mark : Nat) (zones : List Range) (t : Three)
    (h : guardedAt raw w opener mark zones = some t) :
    t.receiver.lo = opener ∧ t.field.lo = mark+1 ∧ t.argument.hi = w.hi := by
  unfold guardedAt at h
  dsimp at h
  split at h
  · have exact := Option.some.inj h
    subst t
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

#print axioms guarded_preserves_physical_order
#print axioms guarded_reports_only_clear_delimiter
#print axioms inside_delimiter_cannot_supply_spans
#print axioms guarded_regions_cannot_shift_field_start

end Dots.I137.C667.Mask
