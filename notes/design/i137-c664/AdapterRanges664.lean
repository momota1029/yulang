import CompareTransport664

namespace I137Observer662.C664

/-- Rust Range::is_empty uses end <= start, not just endpoint equality. -/
def probeRangeTouch (target seen : Span) : Prop :=
  if seen.hi ≤ seen.lo then target.lo ≤ seen.lo ∧ seen.lo ≤ target.hi
  else seen.lo < target.hi ∧ target.lo < seen.hi

theorem ordered_probe_touch_exact (target seen : Span) (ordered : seen.lo ≤ seen.hi) :
    probeRangeTouch target seen ↔ PhysicalTouch target seen := by
  by_cases h : seen.hi ≤ seen.lo
  · have eq : seen.lo = seen.hi := by omega
    simp [probeRangeTouch, PhysicalTouch, eq]
  · have pos : seen.lo < seen.hi := by omega
    have ne : seen.lo ≠ seen.hi := by omega
    simp [probeRangeTouch, PhysicalTouch, h, pos, ne]

theorem reversed_input_exposes_scope :
    probeRangeTouch ⟨100,110⟩ ⟨105,104⟩ ∧ ¬ PhysicalTouch ⟨100,110⟩ ⟨105,104⟩ := by
  simp [probeRangeTouch, PhysicalTouch]

def probeInterferes (ord : Option Nat) (target : Span) (r : Recovery) : Prop :=
  (ord.isSome = true ∧ r.origin = ord) ∨ probeRangeTouch target r.extent

theorem known_owner_probe_exact (ord : Nat) (target : Span) (r : Recovery)
    (ordered : r.extent.lo ≤ r.extent.hi) :
    probeInterferes (some ord) target r ↔ Interferes target ord r := by
  simp [probeInterferes, Interferes, ordered_probe_touch_exact _ _ ordered]

theorem missing_owner_not_equal_missing (target : Span) (r : Recovery)
    (ordered : r.extent.lo ≤ r.extent.hi) :
    probeInterferes none target r ↔ PhysicalTouch target r.extent := by
  simp [probeInterferes, ordered_probe_touch_exact _ _ ordered]

/-- Extra geometric filter in the Rust comparator, separate from matching
the same skeleton or comparing the expected triples. -/
def probeGeometry (target : Span) (t : Three) : Prop :=
  target.lo < t.recv.lo ∧ t.recv.lo < t.recv.hi ∧ t.recv.hi = t.field.lo ∧
  t.field.lo < t.field.hi ∧ t.field.hi < t.arg.lo ∧
  t.arg.lo < t.arg.hi ∧ t.arg.hi = target.hi

theorem probeGeometry_shift (d : Nat) (target : Span) (t : Three) :
    probeGeometry (slide d target) (shiftWanted d t) ↔ probeGeometry target t := by
  simp [probeGeometry, shiftWanted, slide]

#print axioms ordered_probe_touch_exact
#print axioms reversed_input_exposes_scope
#print axioms known_owner_probe_exact
#print axioms missing_owner_not_equal_missing
#print axioms probeGeometry_shift

end I137Observer662.C664
