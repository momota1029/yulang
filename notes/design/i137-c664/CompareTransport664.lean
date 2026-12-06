import RecoveryTransport664

namespace I137Observer662.C664

mutual
/-- Relocate all retained syntax extents without changing nesting or kinds. -/
def mapNode (f : Span → Span) : Node → Node
  | .branch k r cs => .branch k (f r) (mapNodes f cs)
termination_by n => sizeOf n

def mapNodes (f : Span → Span) : List Node → List Node
  | [] => []
  | a :: as => mapNode f a :: mapNodes f as
termination_by ns => sizeOf ns
end

mutual
theorem mapNode_undo {f g : Span → Span} (h : ∀ s, g (f s) = s) (n : Node) :
    mapNode g (mapNode f n) = n := by
  cases n with
  | branch k r cs => rw [mapNode, mapNode, h r, mapNodes_undo h cs]
termination_by sizeOf n

theorem mapNodes_undo {f g : Span → Span} (h : ∀ s, g (f s) = s) (ns : List Node) :
    mapNodes g (mapNodes f ns) = ns := by
  cases ns with
  | nil => rw [mapNodes, mapNodes]
  | cons a as => rw [mapNodes, mapNodes, mapNode_undo h a, mapNodes_undo h as]
termination_by sizeOf ns
end

def shiftBinding (d : Nat) (f : Nat → Nat) (b : Binding) : Binding :=
  ⟨f b.rootOrd, b.myByte+d, mapNodes (slide d) b.body⟩

def shiftWanted (d : Nat) (x : Three) : Three :=
  ⟨slide d x.recv, slide d x.field, slide d x.arg⟩

def unSlide (d : Nat) (s : Span) : Span :=
  ⟨s.lo - d, s.hi - d⟩

theorem unSlide_slide (d : Nat) (s : Span) :
    unSlide d (slide d s) = s := by
  cases s
  simp [unSlide,slide]

/-- Only the originally observed sibling pattern is retained or recovered.
In the reverse direction the full tree map is canceled, not just its spans. -/
theorem topCall_shift_iff (d : Nat) (f : Nat → Nat) (b : Binding) (x : Three) :
    topCall (shiftBinding d f b) (shiftWanted d x) ↔ topCall b x := by
  constructor
  · rintro ⟨whole,rs,fs,inner,as,h⟩
    change mapNodes (slide d) b.body = _ at h
    refine ⟨unSlide d whole, mapNodes (unSlide d) rs, mapNodes (unSlide d) fs,
      unSlide d inner, mapNodes (unSlide d) as, ?_⟩
    have e := congrArg (mapNodes (unSlide d)) h
    rw [mapNodes_undo (unSlide_slide d)] at e
    simpa [mapNodes, mapNode, shiftWanted, unSlide_slide] using e
  · rintro ⟨whole,rs,fs,inner,as,h⟩
    refine ⟨slide d whole, mapNodes (slide d) rs, mapNodes (slide d) fs,
      slide d inner, mapNodes (slide d) as, ?_⟩
    simp [shiftBinding,shiftWanted,h,mapNodes,mapNode]

theorem binding_filter_shift (d : Nat) (f : Nat → Nat) (target : Span)
    (bs : List Binding) :
    (bs.map (shiftBinding d f)).filter (fun b => b.myByte == (slide d target).lo) =
    (bs.filter (fun b => b.myByte == target.lo)).map (shiftBinding d f) := by
  rw [List.filter_map]
  have h : (fun b => b.myByte == (slide d target).lo) ∘ shiftBinding d f =
      (fun b => b.myByte == target.lo) := by
    funext b
    change (b.myByte + d == target.lo + d) = (b.myByte == target.lo)
    by_cases e : b.myByte = target.lo
    · simp [e]
    · have ne : b.myByte + d ≠ target.lo + d := by omega
      exact (beq_eq_false_iff_ne.mpr ne).trans (beq_eq_false_iff_ne.mpr e).symm
  rw [h]

/-- Exact compare result after a coherent relocation of the snapshot.
The fibre hypothesis is required for the selected root if it is unique. -/
theorem compare_shift (d : Nat) (f : Nat → Nat) (target : Span)
    (bs : List Binding) (rs : Option (List Recovery)) (x : Three)
    (fibres : ∀ b, bs.filter (fun k => k.myByte == target.lo) = [b] →
      ∀ j, f j = f b.rootOrd → j = b.rootOrd) :
    compare (slide d target) (bs.map (shiftBinding d f)) (rs.map (List.map (relabel f d)))
      (shiftWanted d x) =
    compare target bs rs x := by
  unfold compare
  rw [binding_filter_shift]
  cases hk : bs.filter (fun k => k.myByte == target.lo) with
  | nil => rfl
  | cons b tail =>
    cases tail with
    | cons c cs => rfl
    | nil =>
      simp only [List.map_cons, List.map_nil]
      have rel := recoverySafe_relabel f d b.rootOrd (fibres b hk) target rs
      have e : (extract (shiftBinding d f b) = some (shiftWanted d x)) ↔ extract b = some x :=
        (extract_same_owner_iff _ _).trans ((topCall_shift_iff _ _ _ _).trans
          (extract_same_owner_iff _ _).symm)
      have hb : (extract (shiftBinding d f b) == some (shiftWanted d x)) =
          (extract b == some x) := by
        cases a : (extract (shiftBinding d f b) == some (shiftWanted d x)) <;>
          cases b' : (extract b == some x) <;> simp_all [beq_iff_eq]
      rw [hb]
      exact congrArg (fun v => (extract b == some x) && v) rel

#print axioms mapNode_undo
#print axioms mapNodes_undo
#print axioms topCall_shift_iff
#print axioms binding_filter_shift
#print axioms compare_shift

end I137Observer662.C664
